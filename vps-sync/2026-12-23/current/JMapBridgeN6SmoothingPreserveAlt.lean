import JMapBridgeN6CoreTripleNorm

namespace Q484.Projection

variable {I E H W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)

theorem n6CoreAlt_zero_iff (v : I → E) :
    n6CoreAlt D ιW v = 0 ↔ ∀ i j, D i (v j) = D j (v i) := by
  let d := fun ij : I × I => D ij.1 (v ij.2) - D ij.2 (v ij.1)
  let w : PiLp 2 (fun _ : I × I => E) := WithLp.toLp 2 d
  constructor
  · intro hv i j
    have hscaled : (Real.sqrt 2)⁻¹ • w = 0 :=
      ιW.injective (hv.trans (map_zero ιW).symm)
    have hw : w = 0 := (smul_eq_zero.mp hscaled).resolve_left (by positivity)
    apply sub_eq_zero.mp
    exact congrArg (fun u : PiLp 2 (fun _ : I × I => E) => u (i,j)) hw
  · intro symm
    have hd : d = 0 := funext fun ij => sub_eq_zero.mpr (symm ij.1 ij.2)
    change ιW ((Real.sqrt 2)⁻¹ • (WithLp.toLp 2 d : PiLp 2 (fun _ : I × I => E))) = 0
    rw [hd]
    simp

/- N6Kodaira, TeX 854: use this at the preserves argument of
n6RegularizedJetOperator and hence n6SmoothingCoreClosure. Instantiate D,
ιH and ιW with the actual geometric core data. Supply the component formula
for the smoothing R from its scalar operator Q, compute the commutator C
and prove its symmetry on closed core forms. The continuity, density and
dual approximation estimates remain separate geometric inputs. -/
theorem n6SmoothingPreserveAlt (R : ℕ → H → I → E)
    (Q : ℕ → E →ₗ[ℝ] E) (C : ℕ → I → E → E)
    (component : ∀ k (v : I → E) i, R k (n6CoreForm ιH v) i = Q k (v i))
    (comm : ∀ k i u, D i (Q k u) = Q k (D i u) + C k i u)
    (symm : ∀ k (v : I → E), (∀ i j, D i (v j) = D j (v i)) →
      ∀ i j, C k i (v j) = C k j (v i)) :
    ∀ k (v : I → E), n6CoreAlt D ιW v = 0 →
      n6CoreAlt D ιW (R k (n6CoreForm ιH v)) = 0 := by
  intro k v hv
  have mixed := (n6CoreAlt_zero_iff D ιW v).mp hv
  apply (n6CoreAlt_zero_iff D ιW _).mpr
  intro i j
  rw [component k v j, component k v i, comm k i, comm k j,
    mixed i j, symm k v mixed i j]

#print axioms n6CoreAlt_zero_iff
#print axioms n6SmoothingPreserveAlt
end Q484.Projection
