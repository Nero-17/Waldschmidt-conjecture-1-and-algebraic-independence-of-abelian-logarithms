import JD19Closed
import JC19Gap
import JC19Inc
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem fixedHyperplaneGapE19 {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (count : powerTorsionSource K L)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I) (d : ℕ)
    (hdim : topologicalKrullDim {x : A.variety.left | f x ∉ U K i} ≤ d) :
    ∃ C : ℕ, ∀ (N n : ℕ) [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F]
      (σ : F →ₐ[K] L) (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      Function.Injective label → 2*d+2 = n → 3*(n+1)*C < N^2 → ∀ q : ℕ, 1 < q →
      let bad := univ.filter fun u : Fin n → ZMod N =>
        ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i
      N^n + (n+1)*bad.card*q < q*N^n := by
  obtain ⟨C,hC⟩ := projectedClosedTorsionD19 E count f i d hdim
  refine ⟨C,?_⟩
  intro N n inst F fld nf alg σ label hi hn hsize q hq bad
  apply columnJointRows_gapC19 hq
  refine intersectionGapC19 (C := C) ?_ hsize
  have hcard : bad.card ≤ C * N^(2*d) := hC N n F σ label hi
  refine (Nat.mul_le_mul_right (N^2) hcard).trans ?_
  rw [Nat.mul_assoc,← pow_add,hn]
end Q484.Main
