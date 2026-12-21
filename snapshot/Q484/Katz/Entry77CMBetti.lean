import Q484.Katz.Entry77CMImage

namespace Q484.Katz
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open scoped Matrix
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K}

theorem entry77_cm_betti (d : CurveBetti W L)
    (f : AddMonoid.End (Point (W.baseChange L))) (ns : ∀ n : ℤ, ¬ ∀ x, f x = n • x)
    (a : ℂ) (acts : ∀ x z, complexPointEmbedding W L x = d.exp z →
      complexPointEmbedding W L (f x) = d.exp (a*z)) :
    ∃ A : Mat2 ℤ, (∀ t : ℤ, A ≠ t • (1 : Mat2 ℤ)) ∧
      ∀ N (hn : N ≠ 0) v, ((d.basis N hn).symm (entry77Action A N v)).val =
        f ((d.basis N hn).symm v).val := by
  have stable (w : ℤ × ℤ) : ∃ u, d.Λ u = a * d.Λ w := by
    apply (d.exactness _).mp
    have e := acts 0 (d.Λ w) ((map_zero _).trans ((d.exactness _).mpr ⟨w,rfl⟩).symm)
    rw [map_zero,map_zero] at e
    exact e.symm
  obtain ⟨u,hu⟩ := stable (1,0)
  obtain ⟨v,hv⟩ := stable (0,1)
  let A : Mat2 ℤ := !![u.1,v.1;u.2,v.2]
  refine ⟨A,?_,?_⟩
  · intro t ht
    have eu : u = t • ((1,0) : ℤ × ℤ) := by
      apply Prod.ext
      · simpa [A] using congrArg (fun M : Mat2 ℤ => M 0 0) ht
      · simpa [A] using congrArg (fun M : Mat2 ℤ => M 1 0) ht
    have hz : d.Λ (1,0) ≠ 0 := by
      intro h
      have he := d.hinj (h.trans (map_zero d.Λ).symm)
      simpa using congrArg Prod.fst he
    have ha : a = (t : ℂ) := by
      apply mul_right_cancel₀ hz
      rw [← hu,eu,map_zsmul,zsmul_eq_mul]
    apply ns t
    intro x
    obtain ⟨z,hz⟩ := d.hexp (complexPointEmbedding W L x)
    apply complexPointEmbedding_injective W L
    rw [acts x z hz.symm,ha,← zsmul_eq_mul,map_zsmul,hz,map_zsmul]
  · intro N hn y
    let π := algebraicPeriod W L d.exp d.Λ d.hexp d.hinj d.exactness N hn (d.ha N hn)
    have coord (w : ℤ × ℤ) : d.basis N hn (π w) = ((w.1 : ZMod N),(w.2 : ZMod N)) :=
      bettiBasis_apply N π
        (algebraicPeriod_surjective W L d.exp d.Λ d.hexp d.hinj d.exactness N hn (d.ha N hn))
        (algebraicPeriod_ker W L d.exp d.Λ d.hexp d.hinj d.exactness N hn (d.ha N hn)) w
    obtain ⟨w,hw⟩ := algebraicPeriod_surjective W L d.exp d.Λ d.hexp d.hinj d.exactness
      N hn (d.ha N hn) ((d.basis N hn).symm y)
    change π w = _ at hw
    have hy : y = d.basis N hn (π w) := by rw [hw,AddEquiv.apply_symm_apply]
    have eq : entry77Action A N y = d.basis N hn (π (w.1 • u + w.2 • v)) := by
      rw [hy,coord,coord]
      ext <;> simp [entry77Action,A,zsmul_eq_mul] <;> ring
    rw [eq,AddEquiv.symm_apply_apply,← hw]
    apply complexPointEmbedding_injective W L
    have per (b : ℤ × ℤ) : complexPointEmbedding W L (π b).val = d.exp ((N : ℚ)⁻¹ • d.Λ b) :=
      algebraicPeriod_complex W L d.exp d.Λ d.hexp d.hinj d.exactness N hn (d.ha N hn) b
    rw [per,acts _ _ (per w),map_add,map_zsmul,map_zsmul,hu,hv]
    have h : d.Λ w = w.1 • d.Λ (1,0) + w.2 • d.Λ (0,1) := by
      rw [← map_zsmul,← map_zsmul,← map_add]
      congr 1
      ext <;> simp
    rw [h]
    congr 1
    simp only [Rat.smul_def,zsmul_eq_mul]
    ring

#print axioms entry77_cm_betti
end Q484.Katz
