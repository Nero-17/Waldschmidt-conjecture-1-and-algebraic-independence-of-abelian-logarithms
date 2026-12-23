import JE19Fixed
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem fixedHyperplaneGapE19_double {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (count : powerTorsionSource K L)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I) (d : ℕ)
    (hdim : topologicalKrullDim {x : A.variety.left | f x ∉ U K i} ≤ d) :
    ∃ C : ℕ, ∀ (N n : ℕ) [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F]
      (σ : F →ₐ[K] L) (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      Function.Injective label → 2*d+2 = n → 3*(n+1)*C < N^2 → 
      let bad := univ.filter fun u : Fin n → ZMod N =>
        ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i
      N^n + (n+1)*bad.card*2 < 2*N^n := by
  obtain ⟨C,hC⟩ := fixedHyperplaneGapE19 E count f i d hdim
  refine ⟨C,?_⟩
  intro N n inst F fld nf alg σ label hi hn hsize
  exact hC N n F σ label hi hn hsize 2 (by decide)

end Q484.Main
/- Q484-acshift-E19-Fixed v11 returned, 1927:312 acshift/gridjoin/root.
220149:33–36,45–46,51–52 direct inputs JC19Inc, JD19Closed, JC19Gap and JE19Fixed match 1943.
Source b0c77f4a6ac0e6a2492a8c6cc7501bfbb798efc2ae13c9f68bf5416d85d27454
Artifact f383c9744f3f869cffd5f3375c610152ccd05f178f29b35a75e4cc89a21656ff
Local interface only. Transitive closure and actual powerTorsionSource application outstanding. -/
