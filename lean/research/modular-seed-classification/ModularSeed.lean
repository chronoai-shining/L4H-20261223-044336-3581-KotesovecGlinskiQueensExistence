import Mathlib

namespace GlinskiModular

/-- A toroidal seed occupies every residue once along each of the six attack axes. -/
def HasSeed (m : ℕ) : Prop :=
  ∃ x y z : ZMod m → ZMod m,
    (∀ i, x i + y i + z i = 0) ∧
    Function.Bijective x ∧ Function.Bijective y ∧ Function.Bijective z ∧
    Function.Bijective (fun i => x i - y i) ∧
    Function.Bijective (fun i => y i - z i) ∧
    Function.Bijective (fun i => z i - x i)

private def moment (m k : ℕ) : ℤ := ∑ i ∈ Finset.range m, (i : ℤ) ^ k

private theorem moment_one (m : ℕ) : 2 * moment m 1 = (m : ℤ) * (m - 1) := by
  induction m with
  | zero => simp [moment]
  | succ n ih =>
    simp only [moment, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [mul_add, ih]
    ring

private theorem moment_two (m : ℕ) :
    6 * moment m 2 = (m : ℤ) * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => simp [moment]
  | succ n ih =>
    simp only [moment, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [mul_add, ih]
    ring

private theorem moment_four (m : ℕ) :
    30 * moment m 4 = (m : ℤ) * (m - 1) * (2 * m - 1) * (3 * (m : ℤ)^2 - 3 * m - 1) := by
  induction m with
  | zero => simp [moment]
  | succ n ih =>
    simp only [moment, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [mul_add, ih]
    ring

private theorem moment_from_permutation {m : ℕ} [NeZero m]
    {f : ZMod m → ZMod m} (hf : Function.Bijective f) (k : ℕ) :
    ∑ i, f i ^ k = (moment m k : ZMod m) := by
  have hsum := (Equiv.ofBijective f hf).sum_comp (fun j => j ^ k)
  change (∑ i, f i ^ k) = ∑ i : ZMod m, i ^ k at hsum
  have hfin (i : Fin m) : (ZMod.finEquiv m) i = (i.val : ZMod m) := by
    rw [← ZMod.natCast_zmod_val ((ZMod.finEquiv m) i)]
    congr 1
    cases m with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  rw [hsum, ← (ZMod.finEquiv m).toEquiv.sum_comp (fun j => j ^ k)]
  change (∑ i : Fin m, (ZMod.finEquiv m i) ^ k) = _
  simp only [hfin, moment, Int.cast_sum, Int.cast_pow, Int.cast_natCast]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ZMod m)^k) m

theorem coprime_of_seed {m : ℕ} [NeZero m] (h : HasSeed m) : Nat.Coprime 30 m := by
  obtain ⟨x, y, z, hsum, hx, hy, hz, hxy, hyz, hzx⟩ := h
  have h1 : (3 * moment m 1 : ℤ) % m = 0 := by
    have hzero : (∑ i, (x i + y i + z i)) = 0 := by simp [hsum]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hzero
    have h1x := moment_from_permutation hx 1
    have h1y := moment_from_permutation hy 1
    have h1z := moment_from_permutation hz 1
    simp only [pow_one] at h1x h1y h1z
    rw [h1x, h1y, h1z] at hzero
    apply Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_)
    push_cast
    linear_combination hzero
  have h2 : (2 * moment m 2 : ℤ) % m = 0 := by
    have hpoint (i : ZMod m) : (x i - y i)^2 + z i^2 = 2 * x i^2 + 2 * y i^2 := by
      rw [show z i = -(x i + y i) by linear_combination hsum i]
      ring
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod m))) rfl (fun i _ => hpoint i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [moment_from_permutation hxy 2, moment_from_permutation hz 2,
      moment_from_permutation hx 2, moment_from_permutation hy 2] at hs
    apply Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_)
    push_cast
    linear_combination -hs
  have h4 : (24 * moment m 4 : ℤ) % m = 0 := by
    have hpoint (i : ZMod m) :
        (x i - y i)^4 + (y i - z i)^4 + (z i - x i)^4 =
          9 * x i^4 + 9 * y i^4 + 9 * z i^4 := by
      rw [show z i = -(x i + y i) by linear_combination hsum i]
      ring
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod m))) rfl (fun i _ => hpoint i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [moment_from_permutation hxy 4, moment_from_permutation hyz 4,
      moment_from_permutation hzx 4, moment_from_permutation hx 4,
      moment_from_permutation hy 4, moment_from_permutation hz 4] at hs
    apply Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_)
    push_cast
    linear_combination -hs
  obtain ⟨a, ha⟩ : (m : ℤ) ∣ 3 * moment m 1 := Int.dvd_iff_emod_eq_zero.mpr h1
  obtain ⟨b, hb⟩ : (m : ℤ) ∣ 2 * moment m 2 := Int.dvd_iff_emod_eq_zero.mpr h2
  obtain ⟨c, hc⟩ : (m : ℤ) ∣ 24 * moment m 4 := Int.dvd_iff_emod_eq_zero.mpr h4
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have eq1 : 2 * a = 3 * ((m : ℤ) - 1) := mul_left_cancel₀ hm (by
    linear_combination 3 * moment_one m - 2 * ha)
  have eq2 : 3 * b = ((m : ℤ) - 1) * (2 * m - 1) := mul_left_cancel₀ hm (by
    linear_combination moment_two m - 3 * hb)
  have eq4 : 5 * c = 4 * (((m : ℤ) - 1) * (2 * m - 1) * (3 * (m : ℤ)^2 - 3 * m - 1)) :=
    mul_left_cancel₀ hm (by linear_combination 4 * moment_four m - 5 * hc)
  have hnd2 : ¬ 2 ∣ m := by
    intro hd
    have ht : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff m 2).mpr hd
    have he := congrArg (fun a : ℤ => (a : ZMod 2)) eq1
    push_cast at he
    have hz : (2 : ZMod 2) = 0 := by decide
    have hne : (0 : ZMod 2) ≠ -3 := by decide
    apply hne
    simpa [ht, hz] using he
  have hnd3 : ¬ 3 ∣ m := by
    intro hd
    have ht : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).mpr hd
    have he := congrArg (fun a : ℤ => (a : ZMod 3)) eq2
    push_cast at he
    have hz : (3 : ZMod 3) = 0 := by decide
    simp [ht, hz] at he
  have hnd5 : ¬ 5 ∣ m := by
    intro hd
    have ht : (m : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff m 5).mpr hd
    have he := congrArg (fun a : ℤ => (a : ZMod 5)) eq4
    push_cast at he
    have hz : (5 : ZMod 5) = 0 := by decide
    simp [ht, hz] at he
    exact (by decide : (4 : ZMod 5) ≠ 0) he
  change (2 * (3 * 5)).Coprime m
  exact Nat.coprime_mul_iff_left.mpr
    ⟨Nat.prime_two.coprime_iff_not_dvd.mpr hnd2, Nat.coprime_mul_iff_left.mpr
      ⟨Nat.prime_three.coprime_iff_not_dvd.mpr hnd3, (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd5⟩⟩

theorem seed_of_coprime {m : ℕ} (h : Nat.Coprime 30 m) : HasSeed m := by
  have h2 : Nat.Coprime 2 m := (Nat.coprime_mul_iff_left.mp (show (2 * 15).Coprime m from h)).1
  have h3 : Nat.Coprime 3 m := (Nat.coprime_mul_iff_left.mp (show (3 * 10).Coprime m from h)).1
  have h5 : Nat.Coprime 5 m := (Nat.coprime_mul_iff_left.mp (show (5 * 6).Coprime m from h)).1
  have h4 : Nat.Coprime 4 m := Nat.coprime_mul_iff_left.mpr ⟨h2, h2⟩
  have u2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr h2
  have u3 : IsUnit (3 : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).mpr h3
  have u4 : IsUnit (4 : ZMod m) := (ZMod.isUnit_iff_coprime 4 m).mpr h4
  have u5 : IsUnit (5 : ZMod m) := (ZMod.isUnit_iff_coprime 5 m).mpr h5
  have hx : Function.Bijective (fun i : ZMod m => i - 2 * i) := by
    have e : (fun i : ZMod m => i - 2 * i) = ((-1) * ·) := by funext i; ring
    rw [e]
    exact IsUnit.isUnit_iff_mulLeft_bijective.mp isUnit_one.neg
  have hy : Function.Bijective (fun i : ZMod m => 2 * i - (-3) * i) := by
    have e : (fun i : ZMod m => 2 * i - (-3) * i) = (5 * ·) := by funext i; ring
    rw [e]
    exact IsUnit.isUnit_iff_mulLeft_bijective.mp u5
  have hz : Function.Bijective (fun i : ZMod m => (-3) * i - i) := by
    have e : (fun i : ZMod m => (-3) * i - i) = ((-4) * ·) := by funext i; ring
    rw [e]
    exact IsUnit.isUnit_iff_mulLeft_bijective.mp u4.neg
  exact ⟨id, (2 * ·), ((-3) * ·), (fun i => by change i + 2 * i + (-3) * i = 0; ring),
    Function.bijective_id, IsUnit.isUnit_iff_mulLeft_bijective.mp u2,
    IsUnit.isUnit_iff_mulLeft_bijective.mp u3.neg, hx, hy, hz⟩

theorem hasSeed_iff_coprime (m : ℕ) [NeZero m] : HasSeed m ↔ Nat.Coprime 30 m :=
  ⟨coprime_of_seed, seed_of_coprime⟩

#print axioms hasSeed_iff_coprime

end GlinskiModular
