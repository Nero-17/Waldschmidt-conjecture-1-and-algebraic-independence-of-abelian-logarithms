import Q484.JointCrystal.ManyPairLocalMask
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General WeierstrassCurve.Affine Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Letter S)
  (N : ℕ) [NeZero N]
def manyPairAxisCol (y : Fin d → ZMod N) (i : Option S) (j : Fin 2) : ZMod N × ZMod N :=
  (y (h.symm (i,0,j)), y (h.symm (i,1,j)))

variable {G : Option S → Type} [∀ i, AddCommGroup (G i)]
    (target ref : ∀ i, (ZMod N × ZMod N) ≃+ G i)

private def axisMap : (Fin d → ZMod N) →+ (Fin d → ZMod N) where
  toFun y a := let b := h a
               let p := (ref b.1).symm (target b.1 (manyPairAxisCol h N y b.1 b.2.2))
               if b.2.1 = 0 then p.1 else p.2
  map_zero' := by
    funext a
    simp [manyPairAxisCol,show ((0,0) : ZMod N × ZMod N) = 0 from rfl]
  map_add' := by
    intro x y
    funext a
    have eq (i j) : manyPairAxisCol h N (x+y) i j =
        manyPairAxisCol h N x i j + manyPairAxisCol h N y i j := rfl
    simp only [eq,map_add,Pi.add_apply,Prod.fst_add,Prod.snd_add]
    split <;> rfl

private theorem axisMap_col (y : Fin d → ZMod N) (i : Option S) (j : Fin 2) :
    manyPairAxisCol h N (axisMap h N target ref y) i j =
      (ref i).symm (target i (manyPairAxisCol h N y i j)) := by
  let f := fun b : Letter S =>
    let p := (ref b.1).symm (target b.1 (manyPairAxisCol h N y b.1 b.2.2))
    if b.2.1 = 0 then p.1 else p.2
  change (f (h (h.symm (i,0,j))), f (h (h.symm (i,1,j)))) = _
  rw [h.apply_symm_apply,h.apply_symm_apply]
  simp [f]

private theorem axisMap_inv (y : Fin d → ZMod N) :
    axisMap h N ref target (axisMap h N target ref y) = y := by
  have eq (i j) : manyPairAxisCol h N (axisMap h N ref target (axisMap h N target ref y)) i j =
      manyPairAxisCol h N y i j := by rw [axisMap_col,axisMap_col,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply]
  funext a
  obtain ⟨⟨i,b,j⟩,rfl⟩ := h.symm.surjective a
  fin_cases b
  · exact congrArg Prod.fst (eq i j)
  · exact congrArg Prod.snd (eq i j)

def manyPairAxisShift : (Fin d → ZMod N) ≃ₗ[ZMod N] (Fin d → ZMod N) :=
  LinearEquiv.ofBijective ((axisMap h N target ref).toZModLinearMap N)
    ⟨(show Function.LeftInverse (axisMap h N ref target) (axisMap h N target ref) from
       axisMap_inv h N target ref).injective,
     (show Function.RightInverse (axisMap h N ref target) (axisMap h N target ref) from
       axisMap_inv h N ref target).surjective⟩

theorem manyPairAxisShift_col (y : Fin d → ZMod N) (i : Option S) (j : Fin 2) :
    ref i (manyPairAxisCol h N (manyPairAxisShift h N target ref y) i j) =
      target i (manyPairAxisCol h N y i j) := by
  change ref i (manyPairAxisCol h N (axisMap h N target ref y) i j) = _
  rw [axisMap_col,AddEquiv.apply_symm_apply]

private theorem axis_zero (y : Fin d → ZMod N) (i : Option S) (j : Fin 2) :
    manyPairColumn h N (i,j) y = 0 ↔ manyPairAxisCol h N y i j = 0 := by
  refine ⟨fun e => Prod.ext (congrFun e 0) (congrFun e 1),fun e => ?_⟩
  funext a
  fin_cases a
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

theorem manyPairAxisShift_chart (y : Fin d → ZMod N) :
    manyPairAxisShift h N target ref y ∈ manyPairChartSet h N ↔ y ∈ manyPairChartSet h N := by
  have eq (b : Option S × Fin 2) : manyPairColumn h N b (manyPairAxisShift h N target ref y) = 0 ↔
      manyPairColumn h N b y = 0 := by
    rcases b with ⟨i,j⟩
    rw [axis_zero,axis_zero,← map_eq_zero_iff (ref i) (ref i).injective,
      manyPairAxisShift_col,map_eq_zero_iff _ (target i).injective]
  simp only [manyPairChartSet,mem_biUnion,mem_filter,mem_univ,eq]

def manyPairAxisPerm : Equiv.Perm (Multiplicative (Fin d → ZMod N)) :=
  (Multiplicative.toAdd : Multiplicative (Fin d → ZMod N) ≃ _).trans
    ((manyPairAxisShift h N target ref).toEquiv.trans Multiplicative.ofAdd)
theorem manyPairAxisPerm_col (y : Multiplicative (Fin d → ZMod N)) (i : Option S) (j : Fin 2) :
    target i (manyPairAxisCol h N ((manyPairAxisPerm h N target ref).symm y).toAdd i j) =
      ref i (manyPairAxisCol h N y.toAdd i j) := by
  obtain ⟨x,rfl⟩ := (manyPairAxisPerm h N target ref).surjective y
  rw [Equiv.symm_apply_apply]
  exact (manyPairAxisShift_col h N target ref x.toAdd i j).symm

theorem manyPairAxisPerm_chart (y : Multiplicative (Fin d → ZMod N)) :
    ((manyPairAxisPerm h N target ref).symm y).toAdd ∈ manyPairChartSet h N ↔
      y.toAdd ∈ manyPairChartSet h N := by
  obtain ⟨x,rfl⟩ := (manyPairAxisPerm h N target ref).surjective y
  rw [Equiv.symm_apply_apply]
  exact (manyPairAxisShift_chart h N target ref x.toAdd).symm
theorem manyPairAxisPerm_valid {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E E' : Option S → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) Ω) (betti' : ∀ i, CurveBetti (E' i) Ω)
    (M : IntermediateField K Ω) [DecidableEq M]
    (P : (Fin d → ZMod N) → ManyNodePoints E M N) (P' : (Fin d → ZMod N) → ManyNodePoints E' M N)
    (hp : ∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val)
    (hp' : ∀ y i j, Point.map (W' := E' i) (IsScalarTower.toAlgHom K M Ω) (P' y i j).val =
      (manyNodeDecode betti' N (y ∘ h.symm) i j).val)
    (y : Multiplicative (Fin d → ZMod N)) :
    manyPairValid P ((manyPairAxisPerm h N target ref).symm y).toAdd ↔ manyPairValid P' y.toAdd := by
  rw [manyPairValidChart h N betti M P hp, manyPairValidChart h N betti' M P' hp']
  exact not_congr (manyPairAxisPerm_chart h N target ref y)

#print axioms manyPairAxisPerm_valid
#print axioms manyPairAxisPerm_chart
#print axioms manyPairAxisShift_chart
#print axioms manyPairAxisShift_col
end
end Q484.JointCrystal


