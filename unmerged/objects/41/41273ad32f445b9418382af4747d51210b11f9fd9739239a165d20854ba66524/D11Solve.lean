import Mathlib
namespace Q484.TenBridge
variable {E ι : Type*} [AddCommGroup E] [Module ℚ E]

theorem d11_cut_span (v : ι → E) (f : E →ₗ[ℚ] ℚ) (p : ι) (hp : f (v p) ≠ 0) :
    Submodule.span ℚ (Set.range (fun i => v i - (f (v i) / f (v p)) • v p)) =
      Submodule.span ℚ (Set.range v) ⊓ LinearMap.ker f := by
  let P : E →ₗ[ℚ] E := LinearMap.id - (f (v p))⁻¹ • f.smulRight (v p)
  have hP (x : E) : P x = x - (f x / f (v p)) • v p := by
    simp [P, smul_smul, div_eq_mul_inv, mul_comm]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))), ?_⟩
    change f (v i - (f (v i) / f (v p)) • v p) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp, sub_self]
  · intro x hx
    have hx₀ : f x = 0 := LinearMap.mem_ker.mp hx.2
    let W := Submodule.span ℚ (Set.range (fun i => v i - (f (v i) / f (v p)) • v p))
    have h : Submodule.span ℚ (Set.range v) ≤ W.comap P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change P (v i) ∈ W
      exact Submodule.subset_span ⟨i, (hP (v i)).symm⟩
    have hm : P x ∈ W := h hx.1
    rw [hP, hx₀, zero_div, zero_smul, sub_zero] at hm
    exact hm

variable [Fintype ι] [LinearOrder ι]
def d11Cut (v : ι → E) (f : E →ₗ[ℚ] ℚ) : ι → E :=
  let s := Finset.univ.filter fun i => f (v i) ≠ 0
  if h : s.Nonempty then
    let p := s.min' h
    fun i => v i - (f (v i) / f (v p)) • v p
  else v

theorem d11Cut_span (v : ι → E) (f : E →ₗ[ℚ] ℚ) :
    Submodule.span ℚ (Set.range (d11Cut v f)) =
      Submodule.span ℚ (Set.range v) ⊓ LinearMap.ker f := by
  unfold d11Cut
  dsimp only
  split
  · rename_i h
    exact d11_cut_span v f _ (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · rename_i h
    symm
    apply inf_eq_left.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    by_contra hn
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩

def d11Solve (v : ι → E) (rows : List (E →ₗ[ℚ] ℚ)) : ι → E :=
  rows.foldl d11Cut v

theorem d11Solve_spec (rows : List (E →ₗ[ℚ] ℚ)) (v : ι → E) (x : E) :
    x ∈ Submodule.span ℚ (Set.range (d11Solve v rows)) ↔
      x ∈ Submodule.span ℚ (Set.range v) ∧ ∀ f ∈ rows, f x = 0 := by
  induction rows generalizing v with
  | nil => simp [d11Solve]
  | cons f rows ih =>
    change x ∈ Submodule.span ℚ (Set.range (d11Solve (d11Cut v f) rows)) ↔ _
    rw [ih,d11Cut_span]
    simp only [Submodule.mem_inf, LinearMap.mem_ker, List.forall_mem_cons, and_assoc]

variable {n m : ℕ}
def d11Start (n m : ℕ) (i : Fin (n*m)) (z : Fin n × Fin m) : ℚ :=
  if i = finProdFinEquiv z then 1 else 0

theorem d11Start_mem (x : Fin n × Fin m → ℚ) :
    x ∈ Submodule.span ℚ (Set.range (d11Start n m)) := by
  have hx : x = ∑ i : Fin n × Fin m, x i • d11Start n m (finProdFinEquiv i) := by
    funext j
    simp [Finset.sum_apply,d11Start,smul_eq_mul]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

def d11Matrices (rows : List ((Fin n × Fin m → ℚ) →ₗ[ℚ] ℚ)) (k : Fin (n*m)) :
    Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun i j => d11Solve (d11Start n m) rows k (i,j)

theorem d11Matrices_span (V : Submodule ℚ (Fin n × Fin m → ℚ))
    (rows : List ((Fin n × Fin m → ℚ) →ₗ[ℚ] ℚ))
    (he : ∀ x, x ∈ V ↔ ∀ f ∈ rows, f x = 0) :
    Submodule.span ℚ (Set.range fun k (z : Fin n × Fin m) =>
      d11Matrices rows k z.1 z.2) = V := by
  change Submodule.span ℚ (Set.range (d11Solve (d11Start n m) rows)) = V
  ext x
  rw [d11Solve_spec, he, and_iff_right (d11Start_mem x)]
#print axioms d11Matrices_span
end Q484.TenBridge

