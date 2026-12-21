import JE19Fixed
import JAB12N9B2

open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Criterion
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem fixedCommonF19 {K L : Type} [Field K] [NumberField K]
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
      ∀ (x : FullGrid (Fin n) N) (both : FullGrid (Fin n) N → Prop),
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * q * N^n ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N) *
            (N^n + (n+1)*bad.card*q) →
        ∃ a : Option (Fin n) → Fin n → ZMod N,
          both (x + gridTorsionEmbed (Fin n) N a) := by
  obtain ⟨C,hC⟩ := fixedHyperplaneGapE19 E count f i d hdim
  refine ⟨C,?_⟩
  intro N n inst F fld nf alg σ label hi hn hsize q hq bad x both hbudget
  have hgap : N^n + (n+1)*bad.card*q < q*N^n :=
    hC N n F σ label hi hn hsize q hq
  have hlt := columnJointRows_strictAB (n := n) (N := N) (q := q)
    (D := bad.card) hbudget hgap
  by_contra hnone
  have hall : (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ both (x + gridTorsionEmbed (Fin n) N a)) = univ := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    exact iff_true_intro (fun h => hnone ⟨a,h⟩)
  exact (not_lt_of_ge (congrArg Finset.card hall |>.trans Finset.card_univ).ge) hlt

end Q484.Main
