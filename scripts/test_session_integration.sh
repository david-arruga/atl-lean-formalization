#!/usr/bin/env bash
# No network. A disposable bare Git remote arbitrates competing workers.
set -eu
source_dir=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
git init -q --bare -b main upstream
git init -q -b main first
cd first
git config user.name "Session test"
git config user.email "test@example.invalid"
mkdir scripts checks ATL
cp "$source_dir/session.py" scripts/
cp "$source_dir/../lean-toolchain" .
cp "$source_dir/../checks/KernelDependencies.lean" checks/
sed -i '/^import ATL[.]/d' checks/KernelDependencies.lean
printf 'name = "session_test"\ndefaultTargets = ["ATL"]\n[[lean_lib]]\nname = "ATL"\n' >lakefile.toml
printf 'theorem session_sample (n : Nat) : n + 0 = n := by simp\n' >ATL/Sample.lean
printf 'import ATL.Sample\n' >ATL.lean
printf 'import ATL\n#print axioms session_sample\n' >Audit.lean
printf '/.lake/\n' >.gitignore
lake build
git add .
git commit -qm base
git remote add origin "$scratch/upstream"
git push -q origin main
git clone -q ../upstream ../second
base=$(git rev-parse HEAD)
for worker in first second; do
    cd "$scratch/$worker"
    python3 scripts/session.py start "Test $worker" --base "$base"
    git add sessions
    git -c user.name=Test -c user.email=test@example.invalid commit -qm "Start $worker"
done
cd "$scratch/first"
git push -q origin main
if git -C ../second push -q origin main 2>../conflict; then
    echo "Competing writer was accepted" >&2
    exit 1
fi
test "$(git --git-dir=../upstream rev-parse main)" = "$(git rev-parse HEAD)"
python3 scripts/session.py focus "Sample" --module ATL.Sample
python3 scripts/session.py verify "Real Lean integration" --timeout 300
python3 scripts/session.py finish "Integration complete"
git add sessions
git commit -qm close
git push -q origin main
git clone -q ../upstream ../reader
cd ../reader
python3 scripts/session.py status
echo "PASS: real Lean checks, concurrent Git writers and clean readback"
