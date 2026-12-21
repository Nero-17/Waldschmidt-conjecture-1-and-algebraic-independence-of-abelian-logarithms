import CommonMarksRegulators
import Q484.Height.FromMarked

namespace Q484.Signed
open IntermediateField

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem commonMarksRegulatorsScaled (q v t : ι → L) (g : Sym2 ι → L)
    (h : Sym2 ι → L) (hind : AlgebraicIndependent K (Sum.elim q h))
    {A B u x y : L} (hu : u ≠ 0) (hxy : x ≠ y)
    (huK : u ∈ commonMarkField K v t g) (hx : x ∈ commonMarkField K v t g)
    (hy : y ∈ commonMarkField K v t g)
    (hh : ∀ i, h i ∈ commonMarkField K v t g)
    (hq : ∀ i, q i ∈ commonMarkField K v t g)
    (hi : AlgebraicIndependent (commonMarkField K v t g)
      (fun i : Bool => if i then B else A)) :
    let M := Matrix.of fun i j => h s(i,j)
    let b := dotProduct q (M.adjugate.mulVec q)
    let F := commonMarkField K v t g
    b ≠ 0 ∧ adjoin F {regulatorValue M.det b u A B x, regulatorValue M.det b u A B y} =
      adjoin F {A, B} ∧ AlgebraicIndependent F (fun i : Bool =>
        if i then regulatorValue M.det b u A B y else regulatorValue M.det b u A B x) := by
  intro M b F
  have hb : b ≠ 0 := by
    have ht : Transcendental K b := (Q484.Height.regulator_independent K q h hind).transcendental true
    intro e
    rw [e] at ht
    exact ht (isAlgebraic_zero (R := K))
  have hB : B ≠ 0 := by
    have ht : Transcendental F B := hi.transcendental true
    intro e
    rw [e] at ht
    exact ht (isAlgebraic_zero (R := F))
  have base (z : L) (hz : z ∈ F) : z ∈ (⊥ : IntermediateField F L) :=
    (⊥ : IntermediateField F L).algebraMap_mem (⟨z,hz⟩ : F)
  have detmem (N : Matrix ι ι L) (hn : ∀ i j, N i j ∈ F) : N.det ∈ F := by
    let D : Matrix ι ι F := Matrix.of fun i j => ⟨N i j, hn i j⟩
    have eq : F.val D.det = N.det := by
      rw [AlgHom.map_det]
      rfl
    rw [← eq]
    exact D.det.property
  have hd : M.det ∈ F := detmem M (fun i j => hh s(i,j))
  have he := Q484.Height.pencil_det M q 1
  rw [one_smul, one_mul] at he
  have hp := detmem (M + Matrix.vecMulVec q q)
    (fun i j => F.add_mem (hh s(i,j)) (F.mul_mem (hq i) (hq j)))
  rw [he] at hp
  have hbm : b ∈ F := by
    have hsub := F.sub_mem hp hd
    rw [add_sub_cancel_left] at hsub
    exact hsub
  exact ⟨hb, signed_field_eq (base _ hd) (base _ hbm) (base _ huK) (base _ hx)
    (base _ hy) hu hb hB hxy, regulators_over_marks (base _ hd) (base _ hbm)
    (base _ huK) (base _ hx) (base _ hy) hu hb hB hxy hi⟩


theorem commonRegulatorsFromJoint {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q t : ι → L) (g h : Sym2 ι → L) (i j : Sym2 ι → ι)
    (a c : K) (ha : a ≠ 0)
    (formula : ∀ z, algebraMap K L (a^2) * h z =
      g z - t (i z) * (algebraMap K L a * q (j z)) -
      algebraMap K L c * (algebraMap K L a * q (i z)) * (algebraMap K L a * q (j z)))
    {A B u x y : L} (hu : u ≠ 0) (hxy : x ≠ y)
    (huK : u ∈ (⊥ : IntermediateField K L)) (hx : x ∈ (⊥ : IntermediateField K L))
    (hy : y ∈ (⊥ : IntermediateField K L))
    (joint : AlgebraicIndependent K (Sum.elim
      (Sum.elim (Sum.elim (fun k => algebraMap K L a * q k) t) g)
      (fun r : Bool => if r then B else A))) :
    let M := Matrix.of fun i j => h s(i,j)
    let b := dotProduct q (M.adjugate.mulVec q)
    let F := commonMarkField K (fun k => algebraMap K L a * q k) t g
    b ≠ 0 ∧ adjoin F {regulatorValue M.det b u A B x, regulatorValue M.det b u A B y} =
      adjoin F {A, B} ∧ AlgebraicIndependent F (fun i : Bool =>
        if i then regulatorValue M.det b u A B y else regulatorValue M.det b u A B x) := by
  let v := fun k => algebraMap K L a * q k
  let F := commonMarkField K v t g
  have marked : AlgebraicIndependent K (Sum.elim (Sum.elim v t) g) :=
    joint.comp Sum.inl Sum.inl_injective
  have hind := Q484.Height.unscale_joint q h a ha
    (Q484.Height.fine_joint v t g (fun z => algebraMap K L (a^2) * h z) i j c formula marked)
  have hr : Set.range (Sum.elim (Sum.elim v t) g) =
      Set.range v ∪ Set.range t ∪ Set.range g := by
    ext z
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨((k|k)|k), rfl⟩
      · exact Or.inl (Or.inl ⟨k,rfl⟩)
      · exact Or.inl (Or.inr ⟨k,rfl⟩)
      · exact Or.inr ⟨k,rfl⟩
    · rintro ((⟨k,rfl⟩|⟨k,rfl⟩)|⟨k,rfl⟩)
      · exact ⟨Sum.inl (Sum.inl k),rfl⟩
      · exact ⟨Sum.inl (Sum.inr k),rfl⟩
      · exact ⟨Sum.inr k,rfl⟩
  have hi : AlgebraicIndependent F (fun r : Bool => if r then B else A) := by
    unfold F commonMarkField
    rw [← hr]
    exact Q484.Height.independent_over_logField joint
  have hv (k : ι) : v k ∈ F :=
    subset_adjoin K _ (Or.inl (Or.inl (Set.mem_range_self k)))
  have ht (k : ι) : t k ∈ F :=
    subset_adjoin K _ (Or.inl (Or.inr (Set.mem_range_self k)))
  have hg (z : Sym2 ι) : g z ∈ F := subset_adjoin K _ (Or.inr (Set.mem_range_self z))
  have hh (z : Sym2 ι) : h z ∈ F := by
    have hm := F.sub_mem (F.sub_mem (hg z) (F.mul_mem (ht (i z)) (hv (j z))))
      (F.mul_mem (F.mul_mem (F.algebraMap_mem c) (hv (i z))) (hv (j z)))
    have hp : algebraMap K L (a^2) * h z ∈ F := by rw [formula]; exact hm
    have hd := F.div_mem hp (F.algebraMap_mem (a^2))
    rw [mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (pow_ne_zero 2 ha))] at hd
    exact hd
  have hq (k : ι) : q k ∈ F := by
    have hd := F.div_mem (hv k) (F.algebraMap_mem a)
    unfold v at hd
    rw [mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ha)] at hd
    exact hd
  have base : (⊥ : IntermediateField K L) ≤ F := bot_le
  exact commonMarksRegulatorsScaled q v t g h hind hu hxy (base huK) (base hx) (base hy) hh hq hi
end Q484.Signed
