import Mathlib.Analysis.InnerProductSpace.Continuous

namespace Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira 在核心闭性所需的 comm 处调用 n6CreationCommute。
   几何核心仍须给出分部积分 adj、同一标量矩阵 G 的交换式 rel、
   公共零空间 B 的 kill 及其生成词的张成稠密性 dense。
   过闭包时只对固定向量的内积使用连续性。 -/
theorem n6CreationCommute {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E) (G : I → I → ℝ)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (rel : ∀ j i (x : E), D j (A i x) = A i (D j x) + G j i • x)
    (B : Submodule ℝ E) (kill : ∀ i x, x ∈ B → D i x = 0)
    (dense : Dense (Submodule.span ℝ (Set.range fun p : List I × ↥B =>
      p.1.foldr (fun i x => A i x) p.2.val) : Set E)) :
    ∀ i j (u : E), D i (D j u) = D j (D i u) := by
  intro i j u
  let gen := fun p : List I × ↥B => p.1.foldr (fun k x => A k x) p.2.val
  let S := Submodule.span ℝ (Set.range gen)
  have step (k : I) (x : E) (hx : D i (D j x) = D j (D i x)) :
      D i (D j (A k x)) = D j (D i (A k x)) := by
    rw [rel j k x, rel i k x, map_add, map_add, map_smul, map_smul,
      rel i k (D j x), rel j k (D i x), hx]
    exact add_right_comm _ _ _
  have words (v : ↥B) (l : List I) :
      D i (D j (gen (l,v))) = D j (D i (gen (l,v))) := by
    induction l with
    | nil =>
      change D i (D j v.val) = D j (D i v.val)
      rw [kill j _ v.property, kill i _ v.property, map_zero, map_zero]
    | cons k l ih => exact step k (gen (l,v)) ih
  have incl : S ≤ LinearMap.ker ((D i).comp (D j) - (D j).comp (D i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l,v⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (words v l))
  apply ext_inner_right ℝ
  intro v
  have move (a b : I) (x : E) :
      ⟪D a (D b x), v⟫_ℝ = ⟪x, A b (A a v)⟫_ℝ :=
    (adj a (D b x) v).trans (adj b x (A a v))
  let Z := {x : E | ⟪x, A j (A i v)⟫_ℝ = ⟪x, A i (A j v)⟫_ℝ}
  have cont (w : E) : Continuous (fun x : E => ⟪x,w⟫_ℝ) :=
    continuous_id.inner continuous_const
  have closed : IsClosed Z := isClosed_eq (cont (A j (A i v))) (cont (A i (A j v)))
  have sub : (S : Set E) ⊆ Z := by
    intro x hx
    have h : D i (D j x) = D j (D i x) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp (incl hx))
    exact (move i j x).symm.trans ((congrArg (fun w : E => ⟪w,v⟫_ℝ) h).trans (move j i x))
  have hu : u ∈ Z := closure_minimal sub closed (dense u)
  exact (move i j u).trans (Eq.trans hu (move j i u).symm)

#print axioms n6CreationCommute
end Q484.Projection
