import Q484.HeightFull.MarkedUnitSectionLift
import Q484.HeightComplex.PoleTorusScheme
import Q484.HeightComplex.PoleTorValue
import Q484.HeightFull.SigmaExtensionPower
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus MarkedProjection
open scoped CategoryTheory.MonObj
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {L F I R : Type} [Field L] [Field F] [Algebra L F] {J : I → Type}


variable {G B T : Over (Spec (CommRingCat.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]
theorem hpTorusGrid [DecidableEq F] (D : MarkedProjectionData G B F J)
    (T₀ : ∀ i, J i → Over (Spec (CommRingCat.of L))) [∀ i j, GrpObj (T₀ i j)] [∀ i j, IsCommMonObj (T₀ i j)]
    (p : ∀ i j, schemePoints (T₀ i j) (Over.mk (fieldSpecMap L F)) →+ schemePoints B (Over.mk (fieldSpecMap L F)))
    (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
    (inc : ∀ i j, schemeTorus L Unit ⟶ T₀ i j)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc i j)
    (lift : ∀ i j, G ⟶ T₀ i j) [∀ i j, IsMonHom (lift i j)]
    (proj : ∀ i j z, p i j (mapFieldPoints (lift i j) z) = D.base z i)
    (S : ∀ i j, schemePoints B (Over.mk (fieldSpecMap L F)) → schemePoints (T₀ i j) (Over.mk (fieldSpecMap L F)))
    (hs : ∀ i j b, p i j (S i j b) = b)
    (U : ∀ i, J i → Over (Spec (CommRingCat.of L))) (incl : ∀ i j, U i j ⟶ B) [∀ i j, Mono (incl i j)]
    (s : ∀ i j, U i j ⟶ T₀ i j)
    (chart : ∀ i j b, b ≠ 0 → b ≠ D.marks i j → b ≠ -D.marks i j →
       ∃ u : (Over.mk (fieldSpecMap L F)) ⟶ U i j, u ≫ incl i j = b.toMul ∧ u ≫ s i j = (S i j b).toMul)
    {A Y : Type} [AddCommGroup A] (E : SigmaExtension A F)
    (φ : schemePoints B (Over.mk (fieldSpecMap L F)) →+ A)
    (ψ : ∀ i j, schemePoints (T₀ i j) (Over.mk (fieldSpecMap L F)) →+ E.Point (φ (D.marks i j)))
    (hπ : ∀ i j y, (ψ i j y).base = φ (p i j y))
    (ker : ∀ i j a, ψ i j ((κ i j).symm a).val = ⟨0,a⟩)
    (sec : ∀ i j c, c ≠ 0 → c ≠ D.marks i j → c ≠ -D.marks i j →
       ψ i j (S i j c) = E.zeroSection (φ (D.marks i j)) (φ c))
    (rows : Y → R × schemePoints G (Over.mk (fieldSpecMap L F)) ×
      (Bool → Fin 2 → schemePoints B (Over.mk (fieldSpecMap L F)))) :
    let tor := hpMarkedTor (R := R) p κ S hs (fun i j => mapFieldPoints (lift i j))
    let liftT : ∀ i j, schemePoints G (Over.mk (fieldSpecMap L F)) →+
        E.Point (φ (MarkedProjection.marks D.marks i j)) :=
      fun i => match i with
        | .inl a => fun j => (ψ a j).comp (mapFieldPoints (lift a j))
        | .inr _ => fun j => Empty.elim j
    D.TorusData tor ∧
      (∀ (i : I) (j : J i) v, E.model.π (φ (D.marks i j)) (liftT (.inl i) j v) = φ (D.base v i)) ∧
      (∀ y, Good (combined (D.base (rows y).2.1) (rows y).2.2) (MarkedProjection.marks D.marks) →
        ∀ i j, tor (rows y).1 (rows y).2.1 (rows y).2.2 i j =
          ((liftT i j (rows y).2.1).value.toMul : F)) := by
  intro tor liftT
  refine ⟨D.hpTorusData T₀ p κ inc hi lift proj S hs U incl s chart,?_,?_⟩
  · intro i j v
    exact (hπ i j (mapFieldPoints (lift i j) v)).trans (congrArg φ (proj i j v))
  · exact hpTorGridValue E φ D.base D.marks p κ S hs (fun i j => mapFieldPoints (lift i j))
      proj ψ hπ ker sec rows (fun y i j => liftT i j (rows y).2.1) (fun _ _ _ => rfl)
#print axioms hpTorusGrid
theorem hpTorusGridSection [DecidableEq F] (D : MarkedProjectionData G B F J)
    (T₀ : ∀ i, J i → Over (Spec (CommRingCat.of L))) [∀ i j, GrpObj (T₀ i j)] [∀ i j, IsCommMonObj (T₀ i j)]
    (p : ∀ i j, schemePoints (T₀ i j) (Over.mk (fieldSpecMap L F)) →+ schemePoints B (Over.mk (fieldSpecMap L F)))
    (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
    (inc : ∀ i j, schemeTorus L Unit ⟶ T₀ i j)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc i j)
    (lift : ∀ i j, G ⟶ T₀ i j) [∀ i j, IsMonHom (lift i j)]
    (proj : ∀ i j z, p i j (mapFieldPoints (lift i j) z) = D.base z i)
    (S : ∀ i j, schemePoints B (Over.mk (fieldSpecMap L F)) → schemePoints (T₀ i j) (Over.mk (fieldSpecMap L F)))
    (hs : ∀ i j b, p i j (S i j b) = b)
    (U : ∀ i, J i → Over (Spec (CommRingCat.of L))) (incl : ∀ i j, U i j ⟶ B) [∀ i j, Mono (incl i j)]
    (s : ∀ i j, U i j ⟶ T₀ i j)
    (chart : ∀ i j b, b ≠ 0 → b ≠ D.marks i j → b ≠ -D.marks i j →
       ∃ u : (Over.mk (fieldSpecMap L F)) ⟶ U i j, u ≫ incl i j = b.toMul ∧ u ≫ s i j = (S i j b).toMul)
    {A Y : Type} [AddCommGroup A] (E : SigmaExtension A F)
    (φ : schemePoints B (Over.mk (fieldSpecMap L F)) →+ A)
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change p i j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = E.μ (φ a) (φ b) (φ (D.marks i j)))
    (rows : Y → R × schemePoints G (Over.mk (fieldSpecMap L F)) ×
      (Bool → Fin 2 → schemePoints B (Over.mk (fieldSpecMap L F)))) :
    let ψ := fun i j => E.sectionLift (φ (D.marks i j)) (p i j) (κ i j) (S i j) (hs i j) φ (hμ i j)
    let tor := hpMarkedTor (R := R) p κ S hs (fun i j => mapFieldPoints (lift i j))
    let liftT : ∀ i j, schemePoints G (Over.mk (fieldSpecMap L F)) →+
        E.Point (φ (MarkedProjection.marks D.marks i j)) :=
      fun i => match i with
        | .inl a => fun j => (ψ a j).comp (mapFieldPoints (lift a j))
        | .inr _ => fun j => Empty.elim j
    D.TorusData tor ∧
      (∀ (i : I) (j : J i) v, E.model.π (φ (D.marks i j)) (liftT (.inl i) j v) = φ (D.base v i)) ∧
      (∀ y, Good (combined (D.base (rows y).2.1) (rows y).2.2) (MarkedProjection.marks D.marks) →
        ∀ i j, tor (rows y).1 (rows y).2.1 (rows y).2.2 i j =
          ((liftT i j (rows y).2.1).value.toMul : F)) := by
  intro ψ
  refine D.hpTorusGrid T₀ p κ inc hi lift proj S hs U incl s chart E φ ψ
    (fun i j => E.sectionLift_base (φ (D.marks i j)) (p i j) (κ i j) (S i j) (hs i j) φ (hμ i j)) ?_
    (fun i j c _ _ _ => E.sectionLift_section (φ (D.marks i j)) (p i j) (κ i j) (S i j) (hs i j) φ (hμ i j) c) rows
  intro i j a
  have he := E.sectionLift_kernel (φ (D.marks i j)) (p i j) (κ i j) (S i j) (hs i j) φ (hμ i j) ((κ i j).symm a)
  rw [(κ i j).apply_symm_apply] at he
  exact he
#print axioms hpTorusGridSection
end Q484.Height.MarkedProjectionData

