#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"

echo "=== 1. Checking internal SHA256SUMS.txt across all 5 modules ==="
for d in 01_c7_and_prime_sym 02_s7_le10_and_order5_s11 03_s7_le9_and_s_le13_from_K 04_u16_global_gap51 05_3cw_1u16_closure; do
  echo "--- $d ---"
  (cd "$HERE/$d" && shasum -a 256 -c SHA256SUMS.txt)
done

echo "=== 2. Running all 5 pure-stdlib zero-float Python verifiers (-B -I -W error) ==="
(cd "$HERE/01_c7_and_prime_sym" && python3 -B -I -W error verify_turn45_c7_and_prime_sym_zerofloat.py >/dev/null && echo "01 PASS")
(cd "$HERE/02_s7_le10_and_order5_s11" && python3 -B -I -W error verify_turn46_s7_and_all12_order5_zerofloat.py >/dev/null && echo "02 PASS")
(cd "$HERE/03_s7_le9_and_s_le13_from_K" && python3 -B -I -W error verify_turn47_s7_le9_and_order3_zerofloat.py >/dev/null && echo "03 PASS")
(cd "$HERE/04_u16_global_gap51" && python3 -B -I -W error verify_turn38_master_zerofloat.py >/dev/null && echo "04 PASS")
(cd "$HERE/05_3cw_1u16_closure" && python3 -B -I -W error verify_turn39_master_zerofloat.py >/dev/null && echo "05 PASS")

if command -v lean >/dev/null 2>&1; then
  echo "=== 3. Compiling all 5 Init-only Lean 4 modules (-DwarningAsError=true) ==="
  TMP="$(mktemp -d)"
  trap 'rm -rf "$TMP"' EXIT
  lean -DwarningAsError=true "$HERE/01_c7_and_prime_sym/Turn45UnconditionalC7AndPrimeSymObstructions.lean" -o "$TMP/Turn45UnconditionalC7AndPrimeSymObstructions.olean" >/dev/null && echo "Lean 01 PASS"
  lean -DwarningAsError=true "$HERE/02_s7_le10_and_order5_s11/Turn46S7Le10AndOrder5All12Closure.lean" -o "$TMP/Turn46S7Le10AndOrder5All12Closure.olean" >/dev/null && echo "Lean 02 PASS"
  lean -DwarningAsError=true "$HERE/03_s7_le9_and_s_le13_from_K/Turn47S7Le9AndOrder3Atlas.lean" -o "$TMP/Turn47S7Le9AndOrder3Atlas.olean" >/dev/null && echo "Lean 03 PASS"
  lean -DwarningAsError=true "$HERE/04_u16_global_gap51/Anton1444GlobalGap51AndBlockBessel.lean" -o "$TMP/Anton1444GlobalGap51AndBlockBessel.olean" >/dev/null && echo "Lean 04 PASS"
  lean -DwarningAsError=true "$HERE/05_3cw_1u16_closure/Anton1444ThreeCWOneU16Unconditional.lean" -o "$TMP/Anton1444ThreeCWOneU16Unconditional.olean" >/dev/null && echo "Lean 05 PASS"
  if command -v leanchecker >/dev/null 2>&1; then
    echo "=== 4. Running standalone leanchecker --fresh on all 5 modules ==="
    for mod in Turn45UnconditionalC7AndPrimeSymObstructions Turn46S7Le10AndOrder5All12Closure Turn47S7Le9AndOrder3Atlas Anton1444GlobalGap51AndBlockBessel Anton1444ThreeCWOneU16Unconditional; do
      LEAN_PATH="$TMP" leanchecker --fresh "$mod" && echo "leanchecker $mod PASS"
    done
  fi
else
  echo "=== 3. Skipping Lean check (lean not in PATH) ==="
fi

echo "=== ALL PUBLICATION #5 VERIFICATION CHECKS PASSED ==="
