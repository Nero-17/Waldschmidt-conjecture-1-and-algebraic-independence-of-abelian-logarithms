import Q484.Katz.Entry76FrobModel
namespace Q484.Katz.ModelData
open Module
open scoped Classical
set_option maxHeartbeats 1800000

/-- A comparison after scalar extension is encoded by the columns of
the images of a basis. The source operator is linear over the fraction
field of the Witt vectors of the prime field. -/
theorem entry76_trace_compare {k K V : Type} [Field k] [Field K]
    [AddCommGroup V] [Module k V] (ι : k →+* K)
    (φ : V →ₗ[k] V) (b : Basis (Fin 2) k V)
    (M B : Matrix (Fin 2) (Fin 2) K) (hb : B.det ≠ 0)
    (comm : M * B = B * (LinearMap.toMatrix b b φ).map ι) :
    M.trace = ι (LinearMap.trace k V φ) ∧ M.det = ι (LinearMap.det φ) := by
  letI : FiniteDimensional k V := Module.Finite.of_basis b
  have hu := isUnit_iff_ne_zero.mpr hb
  have e := congrArg (fun X => X * B⁻¹) comm
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one] at e
  have d := congrArg Matrix.det comm
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm B.det] at d
  rw [LinearMap.trace_eq_matrix_trace (b := b) (f := φ),← LinearMap.det_toMatrix b]
  constructor
  · rw [e,Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
    simp [Matrix.trace_fin_two]
  · rw [mul_right_cancel₀ hb d]
    simp only [Matrix.det_fin_two, Matrix.map_apply, map_mul, map_sub]

variable {p : ℕ} [Fact p.Prime]

/-- The finite-field inputs are indexed by the special fibre alone.
The comparison records the linear Frobenius on H¹, before any Tate twist.
See Mohajer, arXiv:2611.25399v1, proof of Proposition 10.6, p. 35. -/
theorem entry76_trace_prime
    (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p))
    (H : WeierstrassCurve (ZMod p) → Type) [∀ W, AddCommGroup (H W)] [∀ W, Module ℚ_[p] (H W)]
    (Φ : ∀ W, H W →ₗ[ℚ_[p]] H W)
    (finiteTrace : ∀ W : WeierstrassCurve (ZMod p), W.IsElliptic → LinearMap.trace ℚ_[p] (H W) (Φ W) =
      (((p : ℤ) + 1 - Nat.card W.toAffine.Point : ℤ) : ℚ_[p]))
    (finiteDet : ∀ W : WeierstrassCurve (ZMod p), W.IsElliptic → LinearMap.det (Φ W) = (p : ℚ_[p]))
    (compare : ∀ W : WeierstrassCurve ℤ_[p], IsUnit W.Δ →
      let R := W.map PadicInt.toZMod
      let M := G.frobenius ((W.map (algebraMap ℤ_[p] ℚ_[p])).map (algebraMap ℚ_[p] (PadicComplex p)))
      ∃ (b : Basis (Fin 2) ℚ_[p] (H R)) (B : Matrix (Fin 2) (Fin 2) (PadicComplex p)),
        B.det ≠ 0 ∧ M * B = B * (LinearMap.toMatrix b b (Φ R)).map (algebraMap ℚ_[p] (PadicComplex p))) :
    ∀ W : WeierstrassCurve ℤ_[p], IsUnit W.Δ →
      let M := G.frobenius ((W.map (algebraMap ℤ_[p] ℚ_[p])).map (algebraMap ℚ_[p] (PadicComplex p)))
      ∀ t : PadicComplex p, (t • (1 : Matrix (Fin 2) (Fin 2) (PadicComplex p)) - M).det =
        t^2 - (((p : ℤ) + 1 - Nat.card (W.map PadicInt.toZMod).toAffine.Point : ℤ) :
          PadicComplex p) * t + p := by
  intro W hw M t
  let R := W.map PadicInt.toZMod
  have hr : R.IsElliptic := ⟨by unfold R; rw [WeierstrassCurve.map_Δ]; exact hw.map _⟩
  obtain ⟨b,B,hb,comm⟩ := compare W hw
  obtain ⟨tr,dt⟩ := entry76_trace_compare (algebraMap ℚ_[p] (PadicComplex p)) (Φ R) b M B hb comm
  rw [finiteTrace R hr,map_intCast] at tr
  rw [finiteDet R hr,map_natCast] at dt
  rw [← tr,← dt]
  simp [Matrix.det_fin_two,Matrix.trace_fin_two]
  ring

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem entry76_trace_external
    (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))
    (H : WeierstrassCurve (ZMod 11) → Type) [∀ W, AddCommGroup (H W)] [∀ W, Module ℚ_[11] (H W)]
    (Φ : ∀ W, H W →ₗ[ℚ_[11]] H W)
    (finiteTrace : ∀ W : WeierstrassCurve (ZMod 11), W.IsElliptic → LinearMap.trace ℚ_[11] (H W) (Φ W) =
      ((11 + 1 - Nat.card W.toAffine.Point : ℤ) : ℚ_[11]))
    (finiteDet : ∀ W : WeierstrassCurve (ZMod 11), W.IsElliptic → LinearMap.det (Φ W) = (11 : ℚ_[11]))
    (compare : ∀ W : WeierstrassCurve ℤ_[11], IsUnit W.Δ →
      let R := W.map PadicInt.toZMod
      let M := G.frobenius ((W.map (algebraMap ℤ_[11] ℚ_[11])).map (algebraMap ℚ_[11] (PadicComplex 11)))
      ∃ (b : Basis (Fin 2) ℚ_[11] (H R)) (B : Matrix (Fin 2) (Fin 2) (PadicComplex 11)),
        B.det ≠ 0 ∧ M * B = B * (LinearMap.toMatrix b b (Φ R)).map (algebraMap ℚ_[11] (PadicComplex 11))) :
    G.goodReductionTrace11 := by
  exact entry76_trace_prime G H Φ finiteTrace finiteDet compare

/-- Data of rational crystalline H¹ over the prime-field fibres, with
the two finite-field formulas and the comparison after scalar extension. -/
structure Entry76TraceData
    (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p)) where
  H : WeierstrassCurve (ZMod p) → Type
  [group : ∀ W, AddCommGroup (H W)]
  [moduleH : ∀ W, Module ℚ_[p] (H W)]
  Φ : ∀ W, H W →ₗ[ℚ_[p]] H W
  finiteTrace : ∀ W : WeierstrassCurve (ZMod p), W.IsElliptic →
    LinearMap.trace ℚ_[p] (H W) (Φ W) = (((p : ℤ) + 1 - Nat.card W.toAffine.Point : ℤ) : ℚ_[p])
  finiteDet : ∀ W : WeierstrassCurve (ZMod p), W.IsElliptic → LinearMap.det (Φ W) = (p : ℚ_[p])
  compare : ∀ W : WeierstrassCurve ℤ_[p], IsUnit W.Δ →
    let R := W.map PadicInt.toZMod
    let M := G.frobenius ((W.map (algebraMap ℤ_[p] ℚ_[p])).map (algebraMap ℚ_[p] (PadicComplex p)))
    ∃ (b : Basis (Fin 2) ℚ_[p] (H R)) (B : Matrix (Fin 2) (Fin 2) (PadicComplex p)),
      B.det ≠ 0 ∧ M * B = B * (LinearMap.toMatrix b b (Φ R)).map (algebraMap ℚ_[p] (PadicComplex p))

def entry76TraceInput (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p)) :
    Prop := Nonempty (Entry76TraceData G)

theorem entry76_trace_input
    (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))
    (h : G.entry76TraceInput) : G.goodReductionTrace11 := by
  obtain ⟨d⟩ := h
  letI := d.group
  letI := d.moduleH
  exact entry76_trace_prime G d.H d.Φ d.finiteTrace d.finiteDet d.compare

#print axioms entry76_trace_compare
#print axioms entry76_trace_prime
#print axioms entry76_trace_external
#print axioms entry76_trace_input
end Q484.Katz.ModelData
