import Q484.Signed.Vector

namespace Q484.Signed
open PowerSeries

private theorem first_product_coeff {L : Type*} [Field L] (f g : PowerSeries L)
    (r n : ℕ) (hf : ∀ k < r, coeff k f = 0) (hg : ∀ k < n, coeff k g = 0) :
    coeff (r+n) (f*g) = coeff r f * coeff n g := by
  have hn : (r, n) ∈ Finset.HasAntidiagonal.antidiagonal (r+n) := by simp
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (r,n) hn]
  · rintro ⟨i,j⟩ hij hne
    have he : i + j = r+n := by simpa using hij
    by_cases h : i < r
    · exact mul_eq_zero_of_left (hf i h) _
    · have hj : j < n := by
        by_contra! h'
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact mul_eq_zero_of_right _ (hg j hj)

theorem fraction_corrected_leading {L Frac : Type*} [Field L] [Field Frac]
    (V Z : Fin 2 → PowerSeries L) (a h g : PowerSeries L)
    (emb : PowerSeries L →+* Frac) (hemb : Function.Injective emb)
    (fraction : ∀ i, emb (V i) = emb a * emb (Z i) * emb g / emb h)
    (hh : h ≠ 0) (r : ℕ) (low : ∀ k < r, signedRowCoeff k V = 0)
    (v : Fin 2 → L) (b : L) (hb : b ≠ 0) (hv : v ≠ 0)
    (ac : signedRowCoeff r V = b • v) :
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      ∃ t : L, t ≠ 0 ∧ signedRowCoeff n Z = t • v := by
  classical
  have hV : signedRowCoeff r V ≠ 0 := by rw [ac]; exact smul_ne_zero hb hv
  have hex : ∃ n, signedRowCoeff n Z ≠ 0 := by
    by_contra! hz
    apply hV
    funext i
    have zi : Z i = 0 := by
      ext n
      simpa only [map_zero] using
        (show coeff n (Z i) = 0 from congrFun (hz n) i)
    have vi : V i = 0 := by
      apply hemb
      rw [fraction, zi, map_zero, mul_zero, zero_mul, zero_div]
    simp [signedRowCoeff, vi]
  let n := Nat.find hex
  have hn : signedRowCoeff n Z ≠ 0 := Nat.find_spec hex
  have lo : ∀ k < n, signedRowCoeff k Z = 0 :=
    fun k hk => Classical.byContradiction fun hk' => (Nat.find_min hex hk) hk'
  have cross (i j : Fin 2) : V i * Z j = V j * Z i := by
    apply hemb
    rw [map_mul, map_mul, fraction i, fraction j]
    field_simp [show emb h ≠ 0 from fun e => hh (hemb (e.trans (map_zero emb).symm))]
    <;> ring
  have prop (i j : Fin 2) : v i * signedRowCoeff n Z j = v j * signedRowCoeff n Z i := by
    have eq := congrArg (coeff (r+n)) (cross i j)
    rw [first_product_coeff _ _ r n (fun k hk => congrFun (low k hk) i)
          (fun k hk => congrFun (lo k hk) j),
        first_product_coeff _ _ r n (fun k hk => congrFun (low k hk) j)
          (fun k hk => congrFun (lo k hk) i)] at eq
    change signedRowCoeff r V i * signedRowCoeff n Z j =
      signedRowCoeff r V j * signedRowCoeff n Z i at eq
    rw [ac, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_assoc, mul_assoc] at eq
    exact mul_left_cancel₀ hb eq
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have he : signedRowCoeff n Z = (signedRowCoeff n Z i / v i) • v := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    simpa only [mul_comm] using prop i j
  refine ⟨n,lo,hn,_,?_,he⟩
  intro hz
  rw [hz, zero_smul] at he
  exact hn he

#print axioms fraction_corrected_leading
end Q484.Signed
