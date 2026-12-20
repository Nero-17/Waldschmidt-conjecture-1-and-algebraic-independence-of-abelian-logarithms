import Q484.HeightFull.RankArchGroundUnit
import Q484.HeightFull.RankArchGroundAvoid
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {G T U B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj T] [IsCommMonObj T]
    [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "F" => Over.mk (fieldSpecMap K L)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
theorem rankStopSectionTransfer (R : schemePoints G O) (f : G ⟶ T) [IsMonHom f]
    (p : T ⟶ B) [IsMonHom p] (incl : schemeTorus K Unit ⟶ T)
    (op : U ⟶ B) [Mono op] (s : U ⟶ T)
    (κ₀ : (markedGroundMap p).ker ≃+ Additive Kˣ)
    (s₀ : schemePoints B O → schemePoints T O)
    (hi₀ : ∀ a, (κ₀.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ incl)
    (κ : (mapFieldPoints (L:=L) p).ker ≃+ Additive Lˣ)
    (sec : schemePoints B F → schemePoints T F)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint K L Unit (fun _ => a) ≫ incl)
    (mark : schemePoints B O)
    (chart₀ : ∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
      ∃ v : O ⟶ U, v ≫ op = b.toMul ∧ v ≫ s = (s₀ b).toMul)
    (chart : ∀ b, b ≠ 0 → b ≠ -restrictPoints B (fieldPointArrow K L) mark →
      ∃ v : F ⟶ U, v ≫ op = b.toMul ∧ v ≫ s = (sec b).toMul)
    (good : let b := markedGroundMap p (markedGroundMap f R)
            b ≠ 0 ∧ b ≠ mark ∧ b ≠ -mark) :
    let tr := restrictPoints T (fieldPointArrow K L)
    let e := restrictPoints B (fieldPointArrow K L)
    let x := markedGroundMap f R
    tr x = mapFieldPoints f (restrictPoints G (fieldPointArrow K L) R) ∧
    (∀ a, e (markedGroundMap p a) = mapFieldPoints p (tr a)) ∧
    (∀ u, tr (κ₀.symm (Additive.ofMul u)).val =
      (κ.symm (Additive.ofMul (Units.map (algebraMap K L).toMonoidHom u))).val) ∧
    tr (s₀ (markedGroundMap p x)) = sec (e (markedGroundMap p x)) := by
  intro tr e x
  refine ⟨?_,?_,?_,?_⟩
  · apply Additive.toMul.injective
    exact (Category.assoc (fieldPointArrow K L) R.toMul f).symm
  · intro a
    apply Additive.toMul.injective
    exact (Category.assoc (fieldPointArrow K L) a.toMul p).symm
  · intro u
    apply Additive.toMul.injective
    change fieldPointArrow K L ≫ (κ₀.symm (Additive.ofMul u)).val.toMul = _
    rw [hi₀,← Category.assoc,MarkedProjectionData.hpUnitBaseChange,hi]
    rfl
  · let b := markedGroundMap p x
    have inj := fieldPoints_injective K L B
    obtain ⟨v,hv,ht⟩ := chart₀ b good.1 good.2.1 good.2.2
    obtain ⟨w,hw,hs⟩ := chart (e b) (fun h => good.1 (inj (h.trans (map_zero _).symm)))
      (fun h => good.2.2 (inj (h.trans (map_neg _ _).symm)))
    have eq : w = fieldPointArrow K L ≫ v := by
      apply (cancel_mono op).mp
      rw [hw,Category.assoc,hv]
      rfl
    apply Additive.toMul.injective
    change fieldPointArrow K L ≫ (s₀ b).toMul = (sec (e b)).toMul
    rw [← ht,← hs,eq,Category.assoc]
#print axioms rankStopSectionTransfer
end Q484.Height

