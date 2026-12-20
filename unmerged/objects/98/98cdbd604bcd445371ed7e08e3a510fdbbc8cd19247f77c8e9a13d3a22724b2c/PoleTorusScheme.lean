import Q484.HeightFull.MarkedCoordinateData
import Q484.HeightFull.TorusGalois
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus MarkedProjection
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {L F I R : Type} [Field L] [Field F] [Algebra L F] {J : I → Type}
local notation "X" => Over.mk (fieldSpecMap L F)
local notation "Obj" => Over (Spec (CommRingCat.of L))
variable {G B T : Obj} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]

theorem hpKernelMap (p : schemePoints T X →+ schemePoints B X)
    (κ : p.ker ≃+ Additive Fˣ) (inc : schemeTorus L Unit ⟶ T)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc)
    (g : F ≃ₐ[L] F) (x y : p.ker) (he : g • x.val = y.val) :
    g ((κ x).toMul : F) = ((κ y).toMul : F) := by
  let a := Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (κ x).toMul)
  have ha : κ.symm a = y := by
    apply Subtype.ext
    rw [← he]
    apply Additive.toMul.injective
    change (κ.symm a).val.toMul = galoisArrow g ≫ x.val.toMul
    have hx := hi (κ x)
    rw [κ.symm_apply_apply] at hx
    rw [hi,hx,← Category.assoc,unitPoint_galois]
  have hb := congrArg κ ha
  rw [κ.apply_symm_apply] at hb
  exact congrArg (fun v : Additive Fˣ => (v.toMul : F)) hb

theorem hpSectionMap {U : Obj} (incl : U ⟶ B) [Mono incl] (s : U ⟶ T)
    (S : schemePoints B X → schemePoints T X)
    (g : F ≃ₐ[L] F) (b : schemePoints B X)
    (h : ∃ u : X ⟶ U, u ≫ incl = b.toMul ∧ u ≫ s = (S b).toMul)
    (h' : ∃ u : X ⟶ U, u ≫ incl = (g • b).toMul ∧ u ≫ s = (S (g • b)).toMul) :
    g • S b = S (g • b) := by
  obtain ⟨u,hu,hs⟩ := h
  obtain ⟨v,hv,ht⟩ := h'
  have eq : galoisArrow g ≫ u = v := by
    apply (cancel_mono incl).mp
    rw [Category.assoc,hu,hv]
    rfl
  apply Additive.toMul.injective
  change galoisArrow g ≫ (S b).toMul = _
  rw [← hs,← Category.assoc,eq,ht]
#print axioms hpKernelMap
#print axioms hpSectionMap
end Q484.Height.MarkedProjectionData


