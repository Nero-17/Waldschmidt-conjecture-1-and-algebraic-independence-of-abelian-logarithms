import Q484.Katz.ModelValues
import Q484.Katz.OrdinaryTrace
namespace Q484.Katz.ModelData
open Q484.Crystal WeierstrassCurve

variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
  [DecidableEq K] [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] [IsAlgClosed F]
  (G : ModelData F K)

theorem entry76_short_values (hf : G.formula)
    (horb : ∀ x y, G.family.admissible x y →
      KatzOrbit F (G.frobenius (shortModel x y)) ∧
      (G.frobenius (shortModel x y)).trace = algebraMap F K (G.lift (shortModel x y)).trace ∧
      (G.frobenius (shortModel x y)).det = algebraMap F K (G.lift (shortModel x y)).det) {x y : K}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (ho : G.ordinary (shortModel x y)) (hn : scalars (shortModel x y)) :
    independentValues F (G.frobenius (shortModel x y)) (G.value (shortModel x y)) := by
  letI := ho.1
  have hd := (shortModel x y).isUnit_Δ
  rw [shortModel_delta,isUnit_iff_ne_zero] at hd
  have ha : G.family.admissible x y := ⟨hd,hx,hy,ho,(G.scalar_iff _ _).mpr hn⟩
  obtain ⟨gen,ht,hd'⟩ := horb x y ha
  obtain ⟨u,⟨hu,root,_⟩,_⟩ := (matrix_ordinary_trace_iff ho.2.2.1).mp ho.2.2.2
  obtain ⟨a,he⟩ := descend_root (G.lift (shortModel x y)).trace (G.lift (shortModel x y)).det u
    (by rw [← ht,← hd']; exact root)
  obtain ⟨b,hb,hne,roots⟩ := katz_roots a _ _ ht.symm hd'.symm (by rw [he]; exact root)
    (matrix_ordinary_sep ho.2.2.1 ho.2.2.2)
  let c := fun i => (algebraMap F K (b i) - G.frobenius (shortModel x y) 1 1) /
    G.frobenius (shortModel x y) 1 0
  have eig : ∀ i, KatzEigen (G.frobenius (shortModel x y)) (algebraMap F K (b i)) (c i) :=
    fun i => katz_eigen_of_root gen (roots i)
  have unit : ‖algebraMap F K (b 0)‖ = 1 := by rw [hb,he,hu]
  have hv : 12 * c 0 = G.value (shortModel x y) := by
    have h := unitCoordinate_unique ho.2.2.1 (hf x y hx hy ho) ⟨_,unit,eig 0⟩
    rw [div_eq_iff (by norm_num : (12:K) ≠ 0),mul_comm] at h
    exact h.symm
  exact ⟨katz_value_of_orbit gen b hne c eig hv,b,c,unit,hne,hv,katz_independent gen b hne,eig⟩

theorem entry76_normalized_values (hf : G.formula)
    (horb : ∀ x y, G.family.admissible x y →
      KatzOrbit F (G.frobenius (shortModel x y)) ∧
      (G.frobenius (shortModel x y)).trace = algebraMap F K (G.lift (shortModel x y)).trace ∧
      (G.frobenius (shortModel x y)).det = algebraMap F K (G.lift (shortModel x y)).det)
    (W : WeierstrassCurve K) [W.IsElliptic] (u : Kˣ)
    (h₁ : IsAlgebraic ℚ W.a₁) (h₂ : IsAlgebraic ℚ W.a₂)
    (h₃ : IsAlgebraic ℚ W.a₃) (h₄ : IsAlgebraic ℚ W.a₄)
    (h₆ : IsAlgebraic ℚ W.a₆) (hu : IsAlgebraic ℚ (u : K))
    (ho : ∀ e : VariableChange K, G.ordinary (e • W))
    (hn : ∀ e : VariableChange K, scalars (e • W)) :
    ∃ (e : VariableChange K) (x y : K), e.u = u ∧ e • W = shortModel x y ∧
      independentValues F (G.frobenius (e • W)) (G.value (e • W)) := by
  obtain ⟨e,x,y,he,eq,hx,hy,_⟩ := normalize_algebraic W u h₁ h₂ h₃ h₄ h₆ hu
  refine ⟨e,x,y,he,eq,?_⟩
  rw [eq]
  exact G.entry76_short_values hf horb hx hy (eq ▸ ho e) (eq ▸ hn e)

#print axioms entry76_short_values
#print axioms entry76_normalized_values
end Q484.Katz.ModelData

