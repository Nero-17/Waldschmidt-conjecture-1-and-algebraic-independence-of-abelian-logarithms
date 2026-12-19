import Q484.HeightFull.LineKernel
import Q484.HeightComplex.MarkedTorBase
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry IntegralTorus
variable {K I : Type} [Field K] {J : I → Type}
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

set_option maxHeartbeats 2000000 in
theorem markedCentralGround (Rstar : schemePoints G O) (base : I → (G ⟶ B))
    {T : ∀ i, J i → Over (Spec (.of K))} [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (incT : ∀ i j, schemeTorus K Unit ⟶ T i j) (lT : ∀ i j, G ⟶ T i j)
    (f : ∀ i j, T i j ⟶ B) [∀ i j, IsMonHom (f i j)]
    (ker : ∀ i j, IsPullback (incT i j) (lineBase _) (f i j) 1)
    (proj : ∀ i j, lT i j ≫ f i j = base i)
    (Op : ∀ i, J i → Over (Spec (.of K))) (incl : ∀ i j, Op i j ⟶ B)
    (secT : ∀ i j, Op i j ⟶ T i j) (hs : ∀ i j, secT i j ≫ f i j = incl i j)
    (point : ∀ i j, ∃ u : O ⟶ Op i j, u ≫ incl i j = Rstar.toMul ≫ base i) :
    ∃ a : ∀ i, J i → Kˣ, ∀ i j, ∃ u : O ⟶ Op i j, u ≫ incl i j = Rstar.toMul ≫ base i ∧
      ((Additive.ofMul (Rstar.toMul ≫ lT i j) : schemePoints (T i j) O) -
        Additive.ofMul (u ≫ secT i j)).toMul =
        unitSections K Unit (fun _ => Additive.ofMul (a i j)) ≫ incT i j := by
  choose u hu using point
  let d (i : I) (j : J i) := (Additive.ofMul (Rstar.toMul ≫ lT i j) : schemePoints (T i j) O) -
        Additive.ofMul (u i j ≫ secT i j)
  have hd (i : I) (j : J i) : (d i j).toMul ≫ f i j = 𝟙 O ≫ (1 : O ⟶ B) := by
    rw [Category.id_comp]
    let g : schemePoints (T i j) O →+ schemePoints B O :=
      { toFun := fun x => Additive.ofMul (x.toMul ≫ f i j)
        map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := O) (f i j))
        map_add' := fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul (f i j)) }
    change (g (d i j)).toMul = _
    unfold d
    rw [map_sub]
    have eq : g (Additive.ofMul (Rstar.toMul ≫ lT i j)) =
        g (Additive.ofMul (u i j ≫ secT i j)) := by
      change Additive.ofMul ((Rstar.toMul ≫ lT i j) ≫ f i j) = Additive.ofMul ((u i j ≫ secT i j) ≫ f i j)
      rw [Category.assoc,Category.assoc,proj,hs,hu]
    rw [eq,sub_self]
    rfl
  let w (i : I) (j : J i) := (ker i j).lift (d i j).toMul (𝟙 O) (hd i j)
  let v (i : I) (j : J i) := (unitSections K Unit).symm (w i j)
  refine ⟨fun i j => (v i j ()).toMul, fun i j => ⟨u i j, hu i j, ?_⟩⟩
  have hv : (fun _ : Unit => Additive.ofMul (v i j ()).toMul) = v i j := by rfl
  rw [hv,show unitSections K Unit (v i j) = w i j from Equiv.apply_symm_apply _ _]
  exact ((ker i j).lift_fst _ _ _).symm

#print axioms markedCentralGround
end Q484.Height
