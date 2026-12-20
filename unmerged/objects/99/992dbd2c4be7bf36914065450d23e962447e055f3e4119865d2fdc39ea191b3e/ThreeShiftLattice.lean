import Q484.MixedSlots.ThreeShiftIntertwine

namespace Q484.MixedSlots
open Q484.JointCrystal Q484.Height WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1200000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E₀ E : WeierstrassCurve.Affine K} (d₀ : CurveBetti E₀ L) (d : CurveBetti E L)
  (q : Point (E₀.baseChange L) →+ Point (E.baseChange L))
  (c : ℂ) (B : Mat2 ℤ)
  (hexp : ∀ x z, complexPointEmbedding E₀ L x = d₀.exp z →
    complexPointEmbedding E L (q x) = d.exp (c*z))
  (hΛ : ∀ a b : ℤ, c * d₀.Λ (a,b) =
    d.Λ (B 0 0*a + B 0 1*b, B 1 0*a + B 1 1*b))

include hexp hΛ in
theorem three_betti_lattice_apply (N : ℕ) (hn : N ≠ 0) (a b : ℤ) :
    d.basis N hn (torsionProjection N q ((d₀.basis N hn).symm (a,b))) =
      (((B 0 0*a + B 0 1*b : ℤ) : ZMod N), ((B 1 0*a + B 1 1*b : ℤ) : ZMod N)) := by
  have hpre : (d₀.basis N hn).symm ((a : ZMod N),(b : ZMod N)) =
      algebraicPeriod E₀ L d₀.exp d₀.Λ d₀.hexp d₀.hinj d₀.exactness N hn (d₀.ha N hn) (a,b) := by
    apply (d₀.basis N hn).injective
    rw [AddEquiv.apply_symm_apply]
    unfold CurveBetti.basis algebraicBettiBasis
    rw [bettiBasis_apply]
  have hmap : torsionProjection N q
      (algebraicPeriod E₀ L d₀.exp d₀.Λ d₀.hexp d₀.hinj d₀.exactness N hn (d₀.ha N hn) (a,b)) =
      algebraicPeriod E L d.exp d.Λ d.hexp d.hinj d.exactness N hn (d.ha N hn)
        (B 0 0*a + B 0 1*b, B 1 0*a + B 1 1*b) := by
    apply Subtype.ext
    apply complexPointEmbedding_injective E L
    rw [algebraicPeriod_complex]
    exact (hexp _ _ (algebraicPeriod_complex E₀ L d₀.exp d₀.Λ d₀.hexp d₀.hinj
      d₀.exactness N hn (d₀.ha N hn) (a,b))).trans
        (congrArg d.exp (by rw [mul_smul_comm, hΛ]))
  rw [hpre,hmap]
  unfold CurveBetti.basis algebraicBettiBasis
  rw [bettiBasis_apply]

include hexp hΛ in
theorem three_betti_lattice (N : ℕ) (hn : N ≠ 0) :
    threeBettiMatrix d₀ d N hn q = B.map (Int.castRingHom (ZMod N)) := by
  have hcol (j : Fin 2) :
      d.basis N hn (torsionProjection N q ((d₀.basis N hn).symm
        ((1 : Mat2 (ZMod N)) 0 j, (1 : Mat2 (ZMod N)) 1 j))) =
      ((B 0 j : ZMod N),(B 1 j : ZMod N)) := by
    fin_cases j
    · simpa [Matrix.one_apply] using three_betti_lattice_apply d₀ d q c B hexp hΛ N hn 1 0
    · simpa [Matrix.one_apply] using three_betti_lattice_apply d₀ d q c B hexp hΛ N hn 0 1
  ext i j
  fin_cases i
  · exact congrArg Prod.fst (hcol j)
  · exact congrArg Prod.snd (hcol j)

#print axioms three_betti_lattice_apply
#print axioms three_betti_lattice
end
end Q484.MixedSlots
