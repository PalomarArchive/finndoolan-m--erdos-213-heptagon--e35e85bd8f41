/-
Copyright 2026 Finn Doolan.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Heptagon

/-!
# Erdős Problem 213, seven points: the statement of `Challenge.lean`, proved

The theorem is proved as `Erdos213.Heptagon.erdos213For_seven` in `Heptagon/Basic.lean`.
-/

@[expose] public section

namespace Erdos213

/--
The best construction to date, due to Kreisel and Kurz, has $n = 7$.
-/
theorem erdos_213.variants.KK08 : Erdos213For 7 := Heptagon.erdos213For_seven

end Erdos213
