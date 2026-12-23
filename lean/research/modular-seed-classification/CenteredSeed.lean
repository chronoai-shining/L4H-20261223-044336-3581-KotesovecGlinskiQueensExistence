import Target
import ModularSeed

namespace GlinskiModular

def axis (i : Fin 6) (p : GlinskiCell) : ℤ :=
  ![p.1, p.2.1, p.2.2, p.1 - p.2.1, p.2.1 - p.2.2, p.2.2 - p.1] i

/-- A balanced seed has the size of a full placement, and none of its axes collide modulo
the width. This is the kind of finite seed used in the sevenfold composition. -/
def CenteredSeed (n : ℕ) (s : Finset GlinskiCell) : Prop :=
  s.card = 2 * n - 1 ∧
    (∀ p ∈ s, glinskiInside n p) ∧
    ∀ i : Fin 6, Set.InjOn (fun p => axis i p % (↑(2 * n - 1) : ℤ)) (s : Set GlinskiCell)

theorem centeredSeed_hasSeed {n : ℕ} (hn : 0 < n) {s : Finset GlinskiCell}
    (h : CenteredSeed n s) : HasSeed (2 * n - 1) := by
  classical
  let m := 2 * n - 1
  let _ : NeZero m := ⟨by omega⟩
  let e : ZMod m ≃ s := (ZMod.finEquiv m).toEquiv.symm.trans (s.equivFinOfCardEq h.1).symm
  let point (i : ZMod m) : GlinskiCell := (e i).val
  let x (i : ZMod m) : ZMod m := (point i).1
  let y (i : ZMod m) : ZMod m := (point i).2.1
  let z (i : ZMod m) : ZMod m := (point i).2.2
  have haxes (i : Fin 6) : Function.Bijective (fun r : ZMod m => (axis i (point r) : ZMod m)) := by
    apply Finite.injective_iff_bijective.mp
    intro a b he
    apply e.injective
    apply Subtype.ext
    exact h.2.2 i (e a).property (e b).property (ZMod.intCast_eq_intCast_iff' _ _ _ |>.mp he)
  change HasSeed m
  refine ⟨x, y, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hsum := (h.2.1 (point i) (e i).property).1
    simpa only [Int.cast_add, Int.cast_zero, x, y, z] using congrArg (fun a : ℤ => (a : ZMod m)) hsum
  · simpa [axis, x] using haxes 0
  · simpa [axis, y] using haxes 1
  · simpa [axis, z] using haxes 2
  · simpa [axis, x, y] using haxes 3
  · simpa [axis, y, z] using haxes 4
  · simpa [axis, z, x] using haxes 5

theorem centeredSeed_width_coprime {n : ℕ} (hn : 0 < n) {s : Finset GlinskiCell}
    (h : CenteredSeed n s) : Nat.Coprime 30 (2 * n - 1) := by
  let _ : NeZero (2 * n - 1) := ⟨by omega⟩
  exact coprime_of_seed (centeredSeed_hasSeed hn h)

#print axioms centeredSeed_width_coprime

end GlinskiModular
