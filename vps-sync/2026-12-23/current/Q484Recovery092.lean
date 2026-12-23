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

private theorem recovery092_filter {α : Type} {s : Finset α} {p : α → Prop}
    {dp : DecidablePred p} {a : α} (h : a ∈ @Finset.filter α p dp s) : p a := by
  letI : DecidablePred p := dp
  exact (Finset.mem_filter.mp h).2

theorem gridSelection.selectedProjection092 {K L : Type} [Field K] [NumberField K]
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
  obtain ⟨q,accept,arch,_,hcs,hinc,_,hcount,ha,_,_,_,hrows⟩ :=
    gridSelection.projectedMarkedRows C Q label place p σ b f i hV B rows
      g s c e₀ height Cinc H G sel
  have hsize := gridSelection_sizeF19 (Nat.choose_pos hs) hCinc hinc

  let both := fun y : FullGrid (Fin n) N => chartKeep C 0 label (discShear (b w) y) ∧
    ∀ j, rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label y j)) ∧
      rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) y) j))

  let bad := univ.filter fun u : Fin n → ZMod N =>
    ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i
  let chart := fun y : FullGrid (Fin n) N => ∀ j,
    ∃ (k : I) (hk : inChart ((projectAmbient E L
      (receivingPoints E (σ w) (gridBlock 0 label y j))).toMul.left ≫ f) k),
      affineCoord ((projectAmbient E L
        (receivingPoints E (σ w) (gridBlock 0 label y j))).toMul.left ≫ f) k hk i ≠ 0
  have happly : ∀ y, accept w y → chart (discShear (b w) y) → both y := by
    intro y hy hc
    apply hrows w y hy
    intro j
    obtain ⟨k,hk,hne⟩ := hc j
    exact (Q484.Mixed.receiving_chart_iff E f i (σ w) _).mp
      ((affineCoord_ne _ k hk i).mp hne)
  have hp : 0 < (receivingPlaces F place).card := Finset.card_pos.mpr ⟨w.val,w.property⟩
  obtain ⟨hqgt,_,hfree⟩ := selectionCountAB (n := n) (N := N) (q := q)
    (archPlaces := Fintype.card (InfinitePlace F)) hcs hp hcount
  refine hC N n F (σ w) label hi (by omega) hsize q hqgt x both ?_
  refine columnJointRows_budgetAB bad le_rfl hfree ?_
  have ht := translatedShearBudget1720 (b w) q (accept w) chart both (ha w) happly x
  refine ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right q ?_) _)
  refine le_trans (Finset.card_le_card ?_) (projectedColumnUnion1802 (b w) x bad)
  intro a ha'
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hn
  apply recovery092_filter ha'
  intro j
  let u := j.elim (x.2.1 + x.1.val • b w) x.2.2 + a j
  have he : gridBlock 0 label (discShear (b w) x + gridTorsionEmbed (Fin n) N a) j =
      label u := by
    cases j with
    | none =>
      change (x.1 + 0).val • (0 : fieldRows E.total F) +
        label (x.2.1 + x.1.val • b w + a none) = label (x.2.1 + x.1.val • b w + a none)
      rw [smul_zero,zero_add]
    | some k => rfl
  rw [he]

  have hu : ((projectAmbient E F (label u)).toMul.left ≫ f)
      (⊥ : PrimeSpectrum F) ∈ U K i := by
    by_contra hbad
    exact hn ⟨j,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩
  have hrec := (Q484.Mixed.receiving_chart_iff E f i (σ w) (label u)).mpr hu
  refine ⟨i,hrec,?_⟩
  rw [affineCoord_self]
  exact one_ne_zero
end Q484.Main
