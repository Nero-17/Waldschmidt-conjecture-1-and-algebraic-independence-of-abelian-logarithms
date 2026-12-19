import Q484.CrystalFull.Deuring72TraceSamples

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine
universe u

theorem deuring72_trace_one {K : Type u} {L : Type*}
    [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]
    [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L] [Algebra K L]
    (count : TraceTorsionCount.{u} 0) (E : WeierstrassCurve K) [E.IsElliptic]
    [DecidableEq (E.toAffine.map (algebraMap K L)).FunctionField]
    (A : TraceAtlas (E.toAffine.map (algebraMap K L)))
    (good : E.toAffine.Point → Prop) (hg : ∀ᶠ z in cofinite, good z)
    (P Q : MvPolynomial Bool L)
    (hn : ∀ t : {z : E.toAffine.Point // (∃ n : ℕ, 0 < n ∧ n • z = 0) ∧
        z ∈ affineOpen E.toAffine ∧ good z},
      eval (algebraMap K L ∘ affineCoords E.toAffine t.val) Q ≠ 0)
    (hy : ∀ t : {z : E.toAffine.Point // (∃ n : ℕ, 0 < n ∧ n • z = 0) ∧
        z ∈ affineOpen E.toAffine ∧ good z}, ∃ y : K,
      eval (algebraMap K L ∘ affineCoords E.toAffine t.val) P =
        algebraMap K L y * eval (algebraMap K L ∘ affineCoords E.toAffine t.val) Q) :
    let g : MvPolynomial Bool L →ₐ[L] (E.toAffine.map (algebraMap K L)).FunctionField :=
      aeval (traceFormulaCoords (E.toAffine.map (algebraMap K L)))
    ∃ p q : MvPolynomial Bool K, g Q ≠ 0 ∧ g (MvPolynomial.map (algebraMap K L) q) ≠ 0 ∧
      g P / g Q = g (MvPolynomial.map (algebraMap K L) p) /
        g (MvPolynomial.map (algebraMap K L) q) := by
  intro g
  let S := {z : E.toAffine.Point | (∃ n : ℕ, 0 < n ∧ n • z = 0) ∧
        z ∈ affineOpen E.toAffine ∧ good z}
  obtain ⟨z,hz⟩ := (deuring72_infinite_samples count E good hg).nonempty
  let t₀ : S := ⟨z,hz⟩
  choose y h using hy
  have ker := deuring72_torsion_kernel count E A good hg
  obtain ⟨p,q,nq,eq⟩ := deuring72_descend_fraction
    (fun t : S => affineCoords E.toAffine t.val) (fun t (_ : Unit) => y t)
    (fun _ => P) Q t₀ (hn t₀) (fun t _ => h t) g.toRingHom ker
  exact ⟨p (),q,fun he => hn t₀ ((ker Q).mp he t₀),nq,eq ()⟩

end Q484.Crystal
