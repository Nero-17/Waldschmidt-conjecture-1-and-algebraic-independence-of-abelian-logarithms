import JF19Common
import JF19Numerator
import JG19Joint
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Main
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Q484.Scales Q484.Criterion

open Q484.Projection.ProjectiveChart Q484.PositiveSection

open Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange

theorem gridSelection.fixedActualH19 {K L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [IsAlgClosed L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) (count : powerTorsionSource K L)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I) (g : ℕ) (hg : 0 < g)
    (hdim : topologicalKrullDim {x : A.variety.left | f x ∉ U K i} ≤ (g-1 : ℕ)) :
    ∃ C₀ : ℕ, ∀ (N n : ℕ) [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(receivingPlaces F place) → F →ₐ[K] L)
    (b : ↥(receivingPlaces F place) → Fin n → ZMod N)
    (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ C.U) (B : ℝ)
    (rows : ∀ accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop,
      (∀ w y, accept w y → ∀ j, inChart ((projectAmbient E L (receivingPoints E (σ w) (gridBlock 0 label y j))).toMul.left ≫ f) i) →
      (∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock Q label x j))) ∧
      (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock 0 label y j))))
    (s c e₀ height Cinc : ℕ) (H G : ℝ),
      Function.Injective label → n = 2*g → g+1 ≤ s → C₀ ≤ Cinc →
      gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G →
      ∀ (w : ↥(receivingPlaces F place)) (x : FullGrid (Fin n) N),
        ∃ a : Option (Fin n) → Fin n → ZMod N,
          let y := x + gridTorsionEmbed (Fin n) N a
          chartKeep C 0 label (discShear (b w) y) ∧
          ∀ j, rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label y j)) ∧
            rowBound E C.U C.coord B
              (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) y) j)) := by
  obtain ⟨C₀,hC⟩ := fixedCommonF19 E count f i (g-1) hdim
  refine ⟨C₀,?_⟩
  intro N n inst F fld nf alg base J fin C Q label place mx p pr lies σ b hV B rows
    s c e₀ height Cinc H G hi hn hs hCinc sel w x
  obtain ⟨q,accept,arch,_,_,hinc,_,_,_,_,_,_,hrows⟩ :=
    gridSelection.columnBudgetG19 C Q label place p σ b f i hV B rows
      g s c e₀ height Cinc H G sel
  have hsize := gridSelection_sizeF19 (Nat.choose_pos hs) hCinc hinc
  have hr := hrows w x
  let both := fun y : FullGrid (Fin n) N => chartKeep C 0 label (discShear (b w) y) ∧
    ∀ j, rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label y j)) ∧
      rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) y) j))
  exact hC N n F (σ w) label hi (by omega) hsize q hr.2 x both hr.1

end Q484.Main
