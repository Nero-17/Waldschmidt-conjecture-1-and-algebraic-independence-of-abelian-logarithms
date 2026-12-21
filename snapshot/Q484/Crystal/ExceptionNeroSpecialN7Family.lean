import Q484.Crystal.ExceptionNeroSpecialN7Actual
import Q484.Crystal.ExceptionNeroSpecialN7Canonical

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
set_option maxHeartbeats 1800000

theorem specialN7UnitDegree {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : Finite e.toAddMonoidHom.ker ∧ Finite e.symm.toAddMonoidHom.ker ∧
    (∀ x, e.symm (e x) = (1 : ℕ) • x) ∧ (∀ y, e (e.symm y) = (1 : ℕ) • y) := by
  have fin {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X ≃+ Y) :
      Finite f.toAddMonoidHom.ker := by
    haveI : Subsingleton f.toAddMonoidHom.ker := by
      constructor
      intro x y
      apply Subtype.ext
      apply f.injective
      exact (show f x.val = 0 from x.property).trans
        (show f y.val = 0 from y.property).symm
    infer_instance
  exact ⟨fin e, fin e.symm, fun x => by simp, fun y => by simp⟩

theorem specialN7Family {L α : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Infinite L] [CharP L 3] (spec : α → WeierstrassCurve L) [∀ i, (spec i).IsElliptic]
    (D : WeierstrassCurve L) [D.IsElliptic] (hd : D = ⟨0,0,0,-1,0⟩)
    (ss : ∀ i (P : (spec i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0) :
    ∃ (v : α → VariableChange L) (h : ∀ i, v i • spec i = D)
      (sb : ∀ i, (spec i).toAffine.Point ≃+ D.toAffine.Point),
      (∀ i, (sb i).toAddMonoidHom = traceChangeTo (spec i) (v i) D (h i)) ∧
      (∀ i, TraceRationalMap (sb i).toAddMonoidHom) ∧
      (∀ i, TraceRationalMap (sb i).symm.toAddMonoidHom) ∧
      (∀ i, Finite (sb i).toAddMonoidHom.ker) ∧
      (∀ i, Finite (sb i).symm.toAddMonoidHom.ker) ∧
      (∀ i x, (sb i).symm (sb i x) = (1 : ℕ) • x) ∧
      (∀ i y, sb i ((sb i).symm y) = (1 : ℕ) • y) := by
  choose v h _ using fun i => specialN7Model (spec i) D hd (ss i)
  choose sb he hf hg using fun i => specialN7Actual (spec i) (v i) D (h i)
  exact ⟨v,h,sb,he,hf,hg,fun i => (specialN7UnitDegree (sb i)).1,
    fun i => (specialN7UnitDegree (sb i)).2.1,
    fun i => (specialN7UnitDegree (sb i)).2.2.1,
    fun i => (specialN7UnitDegree (sb i)).2.2.2⟩

theorem specialN7Arrows {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (a j : B →+ B)
    (cycl : ∀ x, a (a x) + a x + x = 0)
    (twist : ∀ x, j (a x) = a (a (j x)))
    (jj : ∀ x, j (j x) = -x) :
    let f := e.symm.toAddMonoidHom.comp (a.comp e.toAddMonoidHom)
    let g := e.symm.toAddMonoidHom.comp (j.comp e.toAddMonoidHom)
    (∀ x, e (f x) = a (e x)) ∧ (∀ x, e (g x) = j (e x)) ∧
    (∀ x, f (f x) + f x + x = 0) ∧ (∀ x, g (f x) = f (f (g x))) ∧
    (∀ x, g (g x) = -x) := by
  intro f g
  have hf : ∀ x, e (f x) = a (e x) := fun x => e.apply_symm_apply _
  have hg : ∀ x, e (g x) = j (e x) := fun x => e.apply_symm_apply _
  refine ⟨hf,hg,?_,?_,?_⟩
  · intro x
    apply e.injective
    rw [map_add,map_add,hf,hf,map_zero]
    exact cycl _
  · intro x
    apply e.injective
    simp only [hf,hg,twist]
  · intro x
    apply e.injective
    rw [hg,hg,jj,map_neg]

#print axioms specialN7Family
#print axioms specialN7Arrows
end Q484.Crystal.NeroFirstCopy
