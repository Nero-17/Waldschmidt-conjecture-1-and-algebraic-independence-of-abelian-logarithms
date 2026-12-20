import Q484.CrystalFull.Deuring72TraceZeros
import Q484.CrystalFull.Deuring72EvalFraction

namespace Q484.CrystalFull
open Q484.Crystal Filter MvPolynomial WeierstrassCurve.Affine

theorem deuring72_field_coords {K L T : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [IsAlgClosed L] [Infinite L] [Infinite T]
    {V : WeierstrassCurve.Affine L} [V.IsElliptic] [DecidableEq V.FunctionField]
    (A : TraceAtlas V) (r : T → V.Point) (inj : Function.Injective r)
    (aff : ∀ t, r t ∈ affineOpen V) (x : T → Bool → K)
    (coords : ∀ t, affineCoords V (r t) = algebraMap K L ∘ x t)
    (P Q : MvPolynomial Bool L) (nz : ∀ t, eval (affineCoords V (r t)) Q ≠ 0)
    (values : ∀ t, ∃ y : K, eval (affineCoords V (r t)) P =
      algebraMap K L y * eval (affineCoords V (r t)) Q) :
    ∃ p q : MvPolynomial Bool K, ∀ᶠ z in cofinite,
      eval (affineCoords V z) (MvPolynomial.map (algebraMap K L) q) ≠ 0 ∧
      eval (affineCoords V z) P / eval (affineCoords V z) Q =
        eval (affineCoords V z) (MvPolynomial.map (algebraMap K L) p) /
          eval (affineCoords V z) (MvPolynomial.map (algebraMap K L) q) := by
  classical
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  choose y hy using values
  have dense (f : MvPolynomial Bool L) : aeval (traceFormulaCoords V) f = 0 ↔
      ∀ t, eval (algebraMap K L ∘ x t) f = 0 := by
    rw [deuring72_zeros A r inj aff f]
    simp only [coords]
  have hn : aeval (traceFormulaCoords V) Q ≠ 0 :=
    fun h => nz t₀ ((deuring72_zeros A r inj aff Q).mp h t₀)
  obtain ⟨p,q,hq,eq⟩ := deuring72_descend_fraction x (fun t (_ : Unit) => y t)
    (fun _ => P) Q t₀ (by rw [← coords]; exact nz t₀)
    (fun t _ => by rw [← coords]; exact hy t)
    (aeval (traceFormulaCoords V)).toRingHom dense
  exact ⟨p (), q, deuring72_eval_fraction A P Q _ _ hn hq (eq ())⟩

end Q484.CrystalFull
