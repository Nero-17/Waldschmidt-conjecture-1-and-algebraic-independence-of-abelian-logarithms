import Q484.MixedFull.TorusReindex
import Q484.MixedFull.TorusGridGalois

namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Geometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {U T : Type} [Fintype U] [Fintype T] {d N : ℕ} [NeZero N]
variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] {A : AbelianVariety K} (E : VectorExtension A)
    {C : Type*} [AddCommGroup C]

theorem torusGridValue_arbitrary (expE : (U → ℂ) →+ C)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (σ : L →+* ℂ) (label : (U ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
      periodValue (complexProductExp expE) N w)
    (τ : F →+* ℂ) :
    ∃ p : Equiv.Perm (U ⊕ T → ZMod N),
      (∀ v i, p v (.inl i) = v (.inl i)) ∧
      (∀ v r, τ ((label v).2.toMul r : F) =
        (σ.comp (algebraMap F L)) ((label (p v)).2.toMul r : F)) ∧
      ∀ (ιe : Fin d ≃ Letter (U ⊕ T)) (a : T → ℤ) (y : FullGrid (U ⊕ T) N),
        Complex.exp (torusGridLinear ιe a
          (fun j => (Q484.FourierCut.gridPoint (fullGridEquiv _ N (torusCenterPerm p y) ∘ ιe) j : ℂ))) =
          ∏ r, τ ((label y.2.1).2.toMul r : F) ^ a r := by
  let q₀ := (AddMonoidHom.snd C (Additive (T → ℂˣ))).comp
    ((vectorEmbedding E T kE σ).comp ((vectorTower E T F L).comp label))
  let q := (AddMonoidHom.snd ℤ (Additive (T → ℂˣ))).comp
    ((vectorEmbedding E T (0 : schemePoints E.total (Over.mk (fieldSpecMap K F)) →+ ℤ) τ).comp label)
  have back (v w) (h : q v = q w) : q₀ v = q₀ w := by
    have hu : (label v).2 = (label w).2 := by
      apply Additive.toMul.injective
      funext r
      apply Units.ext
      apply τ.injective
      exact congrArg (fun z : Additive (T → ℂˣ) => (z.toMul r : ℂ)) h
    exact congrArg (fun z : Additive (T → Fˣ) =>
      (vectorEmbedding E T kE σ (vectorTower E T F L (0,z))).2) hu
  obtain ⟨p,hp,hr⟩ := torusReindex q₀ q (fun v => congrArg Prod.snd (hlab v).symm) back
  have hg (v : U ⊕ T → ZMod N) (r : T) :
      τ ((label v).2.toMul r : F) = (σ.comp (algebraMap F L)) ((label (p v)).2.toMul r : F) :=
    congrArg (fun z : Additive (T → ℂˣ) => (z.toMul r : ℂ)) (hr v)
  refine ⟨p,hp,hg,?_⟩
  intro ιe a y
  rw [torusGridValue E expE kE σ label hlab]
  exact Finset.prod_congr rfl fun r _ => congrArg (fun z : ℂ => z ^ a r) (hg y.2.1 r).symm

#print axioms torusGridValue_arbitrary
end
end Q484.Mixed

