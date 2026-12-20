import Q484.HeightFull.MarkedCoordinateData
import Q484.HeightFull.TorusGalois
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus MarkedProjection
open scoped CategoryTheory.MonObj
set_option Elab.async false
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
theorem hpTorusData (D : MarkedProjectionData G B F J)
    (T₀ : ∀ i, J i → Obj) [∀ i j, GrpObj (T₀ i j)] [∀ i j, IsCommMonObj (T₀ i j)]
    (p : ∀ i j, schemePoints (T₀ i j) X →+ schemePoints B X)
    (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
    (inc : ∀ i j, schemeTorus L Unit ⟶ T₀ i j)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc i j)
    (lift : ∀ i j, G ⟶ T₀ i j) [∀ i j, IsMonHom (lift i j)]
    (proj : ∀ i j z, p i j (mapFieldPoints (lift i j) z) = D.base z i)
    (S : ∀ i j, schemePoints B X → schemePoints (T₀ i j) X)
    (hs : ∀ i j b, p i j (S i j b) = b)
    (U : ∀ i, J i → Obj) (incl : ∀ i j, U i j ⟶ B) [∀ i j, Mono (incl i j)]
    (s : ∀ i j, U i j ⟶ T₀ i j)
    (chart : ∀ i j b, b ≠ 0 → b ≠ D.marks i j → b ≠ -D.marks i j →
       ∃ u : X ⟶ U i j, u ≫ incl i j = b.toMul ∧ u ≫ s i j = (S i j b).toMul) :
    D.TorusData (R := R) (hpMarkedTor p κ S hs (fun i j => mapFieldPoints (lift i j))) := by
  refine ⟨fun i j => schemePoints (T₀ i j) X, inferInstance, inferInstance, p,κ,S,hs,
    fun i j => mapFieldPoints (lift i j),proj,fun g i j z => mapFieldPoints_smul (lift i j) g z,
    ?_,fun g i j => hpKernelMap (p i j) (κ i j) (inc i j) (hi i j) g,rfl⟩
  intro g i j b hb h₁ h₂
  apply hpSectionMap (incl i j) (s i j) (S i j) g b (chart i j b hb h₁ h₂)
  apply chart
  · exact (MulAction.injective g).ne hb |>.trans_eq (smul_zero g).symm
  · rw [← D.marks_map g i j]
    exact (MulAction.injective g).ne h₁
  · rw [← D.marks_map g i j,← smul_neg]
    exact (MulAction.injective g).ne h₂
#print axioms Q484.Height.MarkedProjectionData.hpTorusData
#print axioms Q484.Height.MarkedProjectionData.hpSectionMap
end Q484.Height.MarkedProjectionData





