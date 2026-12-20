import Q484.HeightFull.ActionFieldCover
import Q484.SingleCrystal.ChainSigmaSectionExceptional
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.HeightFull
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A B : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
theorem chainSigmaSectionOrdinary {U : Over (Spec (.of K))} (incl : U ⟶ B) [Mono incl]
    (sec : U ⟶ A) (P : schemePoints B O)
    (r : fieldRows B L → fieldRows A L) :
    let Q := restrictPoints B (fieldPointArrow K L) P
    (∀ a, a ≠ 0 → a ≠ Q → a ≠ -Q →
      ∃ v : Over.mk (fieldSpecMap K L) ⟶ U, v ≫ incl = a.toMul ∧ v ≫ sec = (r a).toMul) →
    ∀ (g : L ≃ₐ[K] L) a, a ≠ 0 → a ≠ Q → a ≠ -Q → g • r a = r (g • a) := by
  intro Q chart g a h0 hp hn
  have fix : g • Q = Q := smul_extendPoints g P
  have i : Function.Injective (fun a : fieldRows B L => g • a) := by
    intro a b h
    exact (inv_smul_smul g a).symm.trans ((congrArg (fun z => g⁻¹ • z) h).trans (inv_smul_smul g b))
  obtain ⟨u,hu,hs⟩ := chart a h0 hp hn
  obtain ⟨v,hv,ht⟩ := chart (g • a) (fun h => h0 (i (h.trans (smul_zero g).symm)))
    (fun h => hp (i (h.trans fix.symm))) (fun h => hn (i (h.trans (by change -Q = g • (-Q); rw [smul_neg,fix]))))
  have he : galoisArrow g ≫ u = v := by
    apply (cancel_mono incl).mp
    rw [Category.assoc,hu,hv]
    rfl
  apply Additive.toMul.injective
  change galoisArrow g ≫ (r a).toMul = _
  rw [← hs,← Category.assoc,he,ht]

theorem chainSigmaSectionSpecial (P : schemePoints B O)
    (r : fieldRows B L → fieldRows A L)
    (s : schemePoints B O → schemePoints A O)
    (hs : ∀ a, restrictPoints A (fieldPointArrow K L) (s a) = r (restrictPoints B (fieldPointArrow K L) a)) :
    let Q := restrictPoints B (fieldPointArrow K L) P
    ∀ a, a = 0 ∨ a = Q ∨ a = -Q → ∃ x, r a = restrictPoints A (fieldPointArrow K L) x := by
  intro Q a ha
  rcases ha with h|h|h
  · exact ⟨s 0,by rw [hs,map_zero,h]⟩
  · exact ⟨s P,by rw [hs,h]⟩
  · exact ⟨s (-P),by rw [hs,map_neg,h]⟩
#print axioms chainSigmaSectionOrdinary
#print axioms chainSigmaSectionSpecial
end Q484.JointCrystal
