import Q484.MixedFull.TorusGridGalois
import Q484.MixedFull.MixedGridWave
import Q484.General.MarkAutomorphism
namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Geometry CategoryTheory Q484.General
open scoped CategoryTheory.MonObj Classical Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {U T : Type} [Fintype T] {d N : ℕ} [NeZero N]
variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] {A : AbelianVariety K} (E : VectorExtension A)
    {C : Type*} [AddCommGroup C]
    (expE : (U → ℂ) →+ C)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (σ : L →+* ℂ) (label : (U ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
      periodValue (complexProductExp expE) N w)

include hlab in
theorem mixedGaloisWave (hi : Function.Injective label)
    (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (g : F ≃ₐ[K] F) (τ : F →+* ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (ιe : Fin d ≃ Letter (U ⊕ T)) :
    ∃ p : Equiv.Perm (U ⊕ T → ZMod N),
      (∀ v, label (p v) = vectorAct E T g (label v)) ∧
      (∀ (a : T → ℤ) (y : FullGrid (U ⊕ T) N),
        Complex.exp (torusGridLinear ιe a
          (fun j => (Q484.FourierCut.gridPoint (fullGridEquiv _ N (torusCenterPerm p y) ∘ ιe) j : ℂ))) =
          ∏ r, τ ((label y.2.1).2.toMul r : F) ^ a r) ∧
      ∀ b : U ⊕ T → ZMod N,
        ∃ M : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∀ y : Multiplicative (Fin d → ZMod N),
          fullGridEquiv _ N (torusCenterPerm p (markAddEquiv b (mixedOrder ιe N y))) ∘ ιe =
            residuePoint (M.val.mulVec y.toAdd) := by
  obtain ⟨p,hp,hζ⟩ := torusGridValue_galois (d := d) E expE kE σ label hlab hi ho g τ hτ
  refine ⟨p,hp,hζ ιe,fun b => ?_⟩
  have ha (x y) : p (x+y) = p x + p y := by
    apply hi
    rw [hp,map_add,map_add,hp,hp,map_add]
  let q : FullGrid (U ⊕ T) N ≃+ FullGrid (U ⊕ T) N := {
    toEquiv := torusCenterPerm p
    map_add' := fun x y => Prod.ext rfl (Prod.ext (ha _ _) (funext fun _ => ha _ _)) }
  exact mixedGridWave ιe (markAddEquiv b) q
#print axioms mixedGaloisWave
end
end Q484.Mixed
