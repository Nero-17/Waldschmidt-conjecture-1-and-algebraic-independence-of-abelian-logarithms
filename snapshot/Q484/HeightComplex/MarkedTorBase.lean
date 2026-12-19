import Q484.HeightFull.MarkedProjectionData
import Q484.HeightFull.TorusChange

namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry IntegralTorus MarkedProjection MarkedUnit
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F I : Type} [Field K] [Field F] [Algebra K F] {J : I → Type}
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    (datum : MarkedProjectionData G B F J)
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "U" => Over.mk (fieldSpecMap K F)
local notation "H" => schemePoints B U

theorem markedTorBase (Rstar : schemePoints G O)
    {T : ∀ i, J i → Over (Spec (.of K))} [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (πT : ∀ i j, schemePoints (T i j) U →+ H)
    (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
    (incT : ∀ i j, schemeTorus K Unit ⟶ T i j)
    (hiT : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ incT i j)
    (lT : ∀ i j, G ⟶ T i j) [∀ i j, IsMonHom (lT i j)]
    (proj : ∀ i j z, πT i j (mapFieldPoints (lT i j) z) = datum.base z i)
    (S : ∀ i j, H → schemePoints (T i j) U) (hsT : ∀ i j b, πT i j (S i j b) = b)
    (Op : ∀ i, J i → Over (Spec (.of K))) (incl : ∀ i j, Op i j ⟶ B) [∀ i j, Mono (incl i j)]
    (secT : ∀ i j, Op i j ⟶ T i j)
    (chartT : ∀ i j b, b ≠ 0 → b ≠ datum.marks i j → b ≠ -datum.marks i j →
       ∃ u : U ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (S i j b).toMul)
    (a : ∀ i, J i → Kˣ)
    (hR : ∀ i j, ∃ u : O ⟶ Op i j, u ≫ incl i j = Rstar.toMul ≫ datum.baseMap i ∧
      ((Additive.ofMul (Rstar.toMul ≫ lT i j) : schemePoints (T i j) O) -
        Additive.ofMul (u ≫ secT i j)).toMul =
        unitSections K Unit (fun _ => Additive.ofMul (a i j)) ≫ incT i j)
    (good : Good (datum.base (restrictPoints G (fieldPointArrow K F) Rstar)) datum.marks) :
    ∀ i j, (markedCoordinate (πT i j) (κ i j) (S i j) (hsT i j)
      (mapFieldPoints (lT i j) (restrictPoints G (fieldPointArrow K F) Rstar)) : F) =
        algebraMap K F (a i j : K) := by
  intro i j
  let r := fieldPointArrow K F
  let z := restrictPoints G r Rstar
  let b := datum.base z i
  let x := mapFieldPoints (lT i j) z
  let t := restrictPoints (T i j) r
  obtain ⟨u,hu,ha⟩ := hR i j
  obtain ⟨v,hv,hs⟩ := chartT i j b (good i).1 ((good i).2 j).1 ((good i).2 j).2
  have eq : r ≫ u = v := by
    apply (cancel_mono (incl i j)).mp
    rw [Category.assoc,hu,hv]
    exact (Category.assoc r Rstar.toMul (datum.baseMap i)).symm
  let w := Additive.ofMul (Units.map (algebraMap K F).toMonoidHom (a i j))
  have hw : r ≫ unitSections K Unit (fun _ => Additive.ofMul (a i j)) =
      unitPoint K F Unit (fun _ => w) :=
    Over.OverMorphism.ext (unitSections_change K F Unit (fun _ => Additive.ofMul (a i j)))
  have hsec : t (Additive.ofMul (u ≫ secT i j)) = S i j b := by
    apply Additive.toMul.injective
    change r ≫ u ≫ secT i j = _
    rw [← Category.assoc,eq,hs]
  have hx : t (Additive.ofMul (Rstar.toMul ≫ lT i j)) = x :=
    congrArg Additive.ofMul (Category.assoc r Rstar.toMul (lT i j)).symm
  have hk : t (Additive.ofMul (Rstar.toMul ≫ lT i j) - Additive.ofMul (u ≫ secT i j)) =
      ((κ i j).symm w).val := by
    apply Additive.toMul.injective
    change r ≫ _ = _
    rw [ha,← Category.assoc,hw,hiT]
  rw [map_sub,hx,hsec] at hk
  let y : (πT i j).ker := ⟨x - S i j (πT i j x),by
    change πT i j _ = 0
    rw [map_sub,hsT,sub_self]⟩
  have hy : y = (κ i j).symm w := by
    apply Subtype.ext
    change x - S i j (πT i j x) = _
    rw [show πT i j x = b from proj i j z,hk]
  change ((κ i j y).toMul : F) = _
  rw [hy,AddEquiv.apply_symm_apply]
  rfl

#print axioms markedTorBase
end
end Q484.Height.MarkedProjectionData
