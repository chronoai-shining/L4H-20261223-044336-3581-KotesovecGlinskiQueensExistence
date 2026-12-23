import CenteredSeed

namespace GlinskiModular

private def combine (width : ℕ) (p q : GlinskiCell) : GlinskiCell :=
  (width * p.1 + q.1, width * p.2.1 + q.2.1, width * p.2.2 + q.2.2)

private theorem axis_combine (width : ℕ) (p q : GlinskiCell) (i : Fin 6) :
    axis i (combine width p q) = width * axis i p + axis i q := by
  fin_cases i <;> simp [axis, combine] <;> ring

private theorem separate_iff_axes {p q : GlinskiCell} :
    glinskiSeparate p q ↔ ∀ i, axis i p ≠ axis i q := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

private theorem mod_combine (m u v : ℤ) : (m * u + v) % m = v % m := by
  calc
    _ = ((m * u) % m + v % m) % m := Int.add_emod _ _ _
    _ = _ := by simp

private theorem combine_eq_components {n k : ℕ} (hk : 0 < k)
    {s t : Finset GlinskiCell} (hs : glinskiQueens n s) (ht : CenteredSeed k t)
    {p p' q q' : GlinskiCell} (hp : p ∈ s) (hp' : p' ∈ s)
    (hq : q ∈ t) (hq' : q' ∈ t) (i : Fin 6)
    (he : axis i (combine (2 * k - 1) p q) = axis i (combine (2 * k - 1) p' q')) :
    p = p' ∧ q = q' := by
  rw [axis_combine, axis_combine] at he
  have hm : (↑(2 * k - 1) : ℤ) ≠ 0 := by
    have hm' : 2 * k - 1 ≠ 0 := by omega
    exact_mod_cast hm'
  have hres := congrArg (fun a : ℤ => a % (↑(2 * k - 1) : ℤ)) he
  have hqeq : q = q' := ht.2.2 i hq hq' (by simpa only [mod_combine] using hres)
  subst q'
  have hpAxis : axis i p = axis i p' := mul_left_cancel₀ hm (add_right_cancel he)
  by_contra hne
  exact (separate_iff_axes.mp (hs.2.2 p hp p' hp' (fun h => hne ⟨h, rfl⟩)) i) hpAxis

private theorem abs_combine_bound {n k m : ℕ} (hn : 0 < n)
    {a b : ℤ} (ha : a.natAbs < n) (hb : b.natAbs < k) :
    (m * a + b).natAbs < m * (n - 1) + k := by
  have ha' : a.natAbs ≤ n - 1 := by omega
  have hm : m * a.natAbs ≤ m * (n - 1) := Nat.mul_le_mul_left m ha'
  calc
    (m * a + b).natAbs ≤ (m * a).natAbs + b.natAbs := Int.natAbs_add_le _ _
    _ = m * a.natAbs + b.natAbs := by simp [Int.natAbs_mul]
    _ < m * (n - 1) + k := Nat.add_lt_add_of_le_of_lt hm hb

private theorem inside_combine {n k m : ℕ} (hn : 0 < n) {p q : GlinskiCell}
    (hp : glinskiInside n p) (hq : glinskiInside k q) :
    glinskiInside (m * (n - 1) + k) (combine m p q) := by
  obtain ⟨hp, hp1, hp2, hp3⟩ := hp
  obtain ⟨hq, hq1, hq2, hq3⟩ := hq
  refine ⟨?_, abs_combine_bound hn hp1 hq1, abs_combine_bound hn hp2 hq2,
    abs_combine_bound hn hp3 hq3⟩
  dsimp only [combine]
  linear_combination (m : ℤ) * hp + hq

private theorem composed_width_count {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    2 * ((2 * k - 1) * (n - 1) + k) - 1 = (2 * n - 1) * (2 * k - 1) := by
  have hnk : 1 ≤ n := hn
  have hkk : 1 ≤ 2 * k := by omega
  have hnew : 1 ≤ 2 * ((2 * k - 1) * (n - 1) + k) := by omega
  have hnn : 1 ≤ 2 * n := by omega
  zify [hnk, hkk, hnew, hnn]
  ring

private def composePlacement (k : ℕ) (s t : Finset GlinskiCell) : Finset GlinskiCell :=
  (s ×ˢ t).image (fun p => combine (2 * k - 1) p.1 p.2)

private theorem composePlacement_is_queens {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {s t : Finset GlinskiCell} (hs : glinskiQueens n s) (ht : CenteredSeed k t) :
    glinskiQueens ((2 * k - 1) * (n - 1) + k) (composePlacement k s t) := by
  classical
  let width := 2 * k - 1
  let merged (q : GlinskiCell × GlinskiCell) := combine width q.1 q.2
  change glinskiQueens _ ((s ×ˢ t).image merged)
  have hinj : Set.InjOn merged (↑(s ×ˢ t) : Set (GlinskiCell × GlinskiCell)) := by
    intro a ha b hb h
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb
    exact Prod.ext_iff.mpr (combine_eq_components hk hs ht ha1 hb1 ha2 hb2 0 (congrArg (axis 0) h))
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hs.1, ht.1, composed_width_count hn hk]
  · intro p hp
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact inside_combine hn (hs.2.1 a ha) (ht.2.1 b hb)
  · intro p hp q hq hne
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
    apply separate_iff_axes.mpr
    intro i he
    exact hne (congrArg merged (Prod.ext_iff.mpr (combine_eq_components hk hs ht ha hc hb hd i he)))

theorem compose_centered_seed {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {s t : Finset GlinskiCell} (hs : glinskiQueens n s) (ht : CenteredSeed k t) :
    ∃ placement : Finset GlinskiCell, glinskiQueens ((2 * k - 1) * (n - 1) + k) placement :=
  ⟨composePlacement k s t, composePlacement_is_queens hn hk hs ht⟩

theorem CenteredSeed.queens {n : ℕ} {s : Finset GlinskiCell} (h : CenteredSeed n s) :
    glinskiQueens n s := by
  refine ⟨h.1, h.2.1, fun p hp q hq hne => separate_iff_axes.mpr (fun i he => ?_)⟩
  exact hne (h.2.2 i hp hq (congrArg (fun a : ℤ => a % (↑(2 * n - 1) : ℤ)) he))

/-- Composing two centered seeds gives another centered seed of product width. -/
theorem compose_two_centered_seeds {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {s t : Finset GlinskiCell} (hs : CenteredSeed n s) (ht : CenteredSeed k t) :
    ∃ placement : Finset GlinskiCell, CenteredSeed ((2 * k - 1) * (n - 1) + k) placement := by
  classical
  let placement := composePlacement k s t
  have hPlacement := composePlacement_is_queens hn hk hs.queens ht
  refine ⟨placement, hPlacement.1, hPlacement.2.1, fun i p hp q hq he => ?_⟩
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
  let m : ℤ := (↑(2 * k - 1) : ℤ)
  let v : ℤ := (↑(2 * n - 1) : ℤ)
  have hm : m ≠ 0 := by dsimp [m]; omega
  rw [composed_width_count hn hk, Nat.cast_mul] at he
  change axis i (combine (2 * k - 1) a b) % (v * m) =
    axis i (combine (2 * k - 1) c d) % (v * m) at he
  have hpq := Int.modEq_iff_dvd.mp he
  rw [axis_combine, axis_combine] at hpq
  change v * m ∣ (m * axis i c + axis i d) - (m * axis i a + axis i b) at hpq
  have hmD : m ∣ (m * axis i c + axis i d) - (m * axis i a + axis i b) := by
    exact dvd_trans (dvd_mul_left m v) hpq
  have hbd : b = d := ht.2.2 i hb hd (by
    have hmod := Int.modEq_iff_dvd.mpr hmD
    change (m * axis i a + axis i b) % m = (m * axis i c + axis i d) % m at hmod
    simpa only [mod_combine] using hmod)
  subst d
  obtain ⟨j, hj⟩ := hpq
  have hj' : axis i c - axis i a = v * j := mul_left_cancel₀ hm (by linear_combination hj)
  have hac : a = c := hs.2.2 i ha hc (Int.modEq_iff_dvd.mpr ⟨j, hj'⟩)
  subst c
  rfl

/-- The seven-cell centered seed from the earlier composition proof. -/
def sevenCellSeed : Finset GlinskiCell :=
  {(-3,2,1), (-2,-1,3), (-1,3,-2), (0,0,0), (1,-3,2), (2,1,-3), (3,-2,-1)}

theorem sevenCellSeed_valid : CenteredSeed 4 sevenCellSeed := by
  let _ : DecidablePred (glinskiInside 4) := fun p => by
    unfold glinskiInside
    infer_instance
  have hInsideAll : ∀ p ∈ sevenCellSeed, glinskiInside 4 p := by decide
  have hsep : ∀ i : Fin 6, ∀ p ∈ sevenCellSeed, ∀ q ∈ sevenCellSeed,
    p ≠ q → axis i p % 7 ≠ axis i q % 7 := by decide
  refine ⟨by decide, hInsideAll, fun i p hp q hq he => ?_⟩
  by_contra hne
  exact hsep i p hp q hq hne he

theorem compose_sevenCellSeed {n : ℕ} (hn : 0 < n) {s : Finset GlinskiCell}
    (hs : glinskiQueens n s) : ∃ t : Finset GlinskiCell, glinskiQueens (7 * n - 3) t := by
  obtain ⟨t, ht⟩ := compose_centered_seed hn (k := 4) (by decide) hs sevenCellSeed_valid
  refine ⟨t, ?_⟩
  convert ht using 1
  omega

#print axioms compose_centered_seed
#print axioms compose_sevenCellSeed
#print axioms compose_two_centered_seeds

end GlinskiModular
