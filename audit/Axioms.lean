module

import Solution

/-!
# Axioms of the main result

Fails if the main theorem comes to depend on anything beyond Lean's three standard axioms
(in particular `sorryAx`, or `Lean.ofReduceBool` from `native_decide`).
-/

/--
info: 'Erdos213.erdos_213.variants.KK08' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos213.erdos_213.variants.KK08
