import Q484.Katz.Entry77JetPoint
import Q484.SignedFull.DirectMixedJetMap

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Signed.Direct MvPolynomial
open Q484.Mixed Q484.CrystalFull
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {F K L : Type} [Field F] [NormedField K] [CharZero K] [Field L] [Algebra L F] {d : ℕ}
abbrev Entry77Aug := Entry77Vars ⊕ (Fin 2 × Fin 2)

def entry77JetPolynomial (W : Fin d → Entry77Aug → MvPolynomial Entry77Aug F)
    (z : Entry77Vars → F) (q : MvPolynomial Entry77Vars F) (k : Fin d → ℕ) :=
  aeval (Sum.elim (C ∘ z) (X : Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) F))
    (mixedJetPoly W (fun _ : Unit => rename Sum.inl q) () k)

theorem entry77JetPolynomial_coeff (σ : F →+* K)
    (W : Fin d → Entry77Aug → MvPolynomial Entry77Aug F)
    (z : Entry77Vars → F) (g : Entry77Vars → MvPowerSeries (Fin d) K)
    (B : Fin 2 × Fin 2 → K)
    (hz : ∀ t, MvPowerSeries.constantCoeff (g t) = σ (z t))
    (hw : let x := Sum.elim g (fun t => MvPowerSeries.C (B t))
          ∀ j t, aeval x (MvPolynomial.map σ (W j t)) = MvPowerSeries.pderiv j (x t))
    (q : MvPolynomial Entry77Vars F) (k : Fin d → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (eval₂Hom (MvPowerSeries.C.comp σ) g q) =
      eval₂Hom σ B (entry77JetPolynomial W z q k) := by
  let x := Sum.elim g (fun t => MvPowerSeries.C (B t))
  have hx : (fun t => MvPowerSeries.constantCoeff (x t)) = Sum.elim (σ ∘ z) B := by
    funext t
    cases t with
    | inl t => exact hz t
    | inr t => simp [x]
  have he : aeval x (MvPolynomial.map σ (rename Sum.inl q)) =
      eval₂Hom (MvPowerSeries.C.comp σ) g q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp; rfl
    | add _ _ hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      simp only [map_mul,rename_X,map_X,aeval_X,hp]
      simp [x,eval₂Hom]
  have comm (p : MvPolynomial Entry77Aug F) :
      eval₂Hom σ B (aeval (Sum.elim (C ∘ z) X) p) =
      aeval (Sum.elim (σ ∘ z) B) (MvPolynomial.map σ p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul,map_mul,aeval_X,map_X,aeval_X]
      cases i <;> simp
  rw [entry77JetPolynomial,comm,mixedJetPoly_map,← he,← hx]
  exact mixedJetPoly_power _ (fun _ : Unit => MvPolynomial.map σ (rename Sum.inl q)) x hw () k

#print axioms entry77JetPolynomial_coeff
end
end Q484.Katz
