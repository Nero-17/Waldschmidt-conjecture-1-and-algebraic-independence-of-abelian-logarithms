import Q484.Main.GridSelection
import Q484.Main.SelectedRows
import Q484.Local.DiscReceivingRows
import Q484.Division.ReceivingRows
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Main
set_option maxHeartbeats 9000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Q484.Scales

open Q484.Projection.ProjectiveChart Q484.PositiveSection

open Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange

set_option synthInstance.maxSize 8192

private theorem n9ShearColumnCount {n N : ℕ} [NeZero N]
    (b : Fin n → ZMod N) (x : FullGrid (Fin n) N) (j : Option (Fin n))
    (t : Fin n → ZMod N) :
    (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      gridLabel (discShear b (x + gridTorsionEmbed (Fin n) N a)) j = t).card =
      Fintype.card (Fin n → ZMod N) ^ n := by
  let v := gridLabel (discShear b x) j
  have eq (a : Option (Fin n) → Fin n → ZMod N) :
      gridLabel (discShear b (x + gridTorsionEmbed (Fin n) N a)) j = v + a j := by
    unfold v
    cases j with
    | none =>
      change x.2.1 + a none + (x.1 + 0).val • b = x.2.1 + x.1.val • b + a none
      rw [add_zero,add_right_comm]
    | some i => rfl
  have cut : (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      gridLabel (discShear b (x + gridTorsionEmbed (Fin n) N a)) j = t) =
      (univ.filter fun a : Option (Fin n) → Fin n → ZMod N => a j = t - v) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,eq,eq_sub_iff_add_eq,add_comm v]
  rw [cut]
  simpa only [Fintype.piFinset_univ,card_univ,Fintype.card_option,Fintype.card_fin,
    Nat.add_sub_cancel] using
    Fintype.card_filter_piFinset_const_eq_of_mem univ j (mem_univ (t - v))

/- Pass the unchanged witnesses and entire translated output of
gridSelection.recovery097TranslatedRows as h097 at Recovery111.
For Recovery112/N9Selection the bad-set budget still needs a geometric
proof and the existential shift below depends on j. It cannot supply a
single shift satisfying all chart tests. -/

theorem n9AcceptedColumnFibres {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {L : Type} [NontriviallyNormedField L] [Algebra K L]
    (σ : ↥(receivingPlaces F place) → F →ₐ[K] L)
    (b : ↥(receivingPlaces F place) → Fin n → ZMod N)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I)
    (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ C.U) (B : ℝ)
    (rows : ∀ accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop,
      (∀ w y, accept w y → ∀ j, inChart ((projectAmbient E L (receivingPoints E (σ w) (gridBlock 0 label y j))).toMul.left ≫ f) i) →
      (∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock Q label x j))) ∧
      (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock 0 label y j))))
    (g s c e₀ height Cinc : ℕ) (H G : ℝ)     (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G)
      (q : ℕ) (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
        (arch : InfinitePlace F → FullGrid (Fin n) N → Prop) (h097 :
      0 < q ∧ c ≤ s ∧ 3 * (s.choose (g+1) * (Fintype.card (Option (Fin n))*Cinc)) < N^2 ∧
      3 * (s*s) < Fintype.card (Option (Fin n) → Fin n → ZMod N) ∧
      3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ w x, accept w x → ∀ (hx : chartKeep C Q label x) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock Q label x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀) ∧

      ∀ w : ↥(receivingPlaces F place),
        let chart := fun y : FullGrid (Fin n) N => ∀ j,
          ((projectAmbient E F (gridBlock 0 label y j)).toMul.left ≫ f)
            (⊥ : PrimeSpectrum F) ∈ U K i
        let both := fun x : FullGrid (Fin n) N =>
          chartKeep C 0 label (discShear (b w) x) ∧ ∀ j,
          rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label x j)) ∧
          rowBound E C.U C.coord B
            (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) j))
        (∀ x, accept w x → chart (discShear (b w) x) → both x) ∧
        ∀ x : FullGrid (Fin n) N,
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N) +
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ chart (discShear (b w) x + gridTorsionEmbed (Fin n) N a)).card * q) :
    let M := Fintype.card (Fin n → ZMod N)
    (receivingPlaces F place).Nonempty ∧
    (∃ v, receivingIndex F place v ∈ (univ : Finset ↥(receivingPlaces F place))) ∧
    1 < q ∧ 0 < c ∧ 0 < n ∧
    ∀ (w : ↥(receivingPlaces F place)) (x : FullGrid (Fin n) N) (j : Option (Fin n)),
      let y := fun a => x + gridTorsionEmbed (Fin n) N a
      let col := fun a => gridLabel (discShear (b w) (y a)) j
      let fibre := fun t => univ.filter fun a => col a = t
      let D := univ.filter fun t => ¬ ∃ a, col a = t ∧ accept w (y a)
      (∀ t, (fibre t).card = M^n ∧
        ((fibre t).filter fun a => accept w (y a)).card +
        ((fibre t).filter fun a => ¬ accept w (y a)).card = M^n) ∧
      q * D.card ≤ M ∧
      ∀ bad : Finset (Fin n → ZMod N), q * bad.card + M < q * M →
        ∃ a, accept w (y a) ∧ col a ∉ bad := by
  intro M
  obtain ⟨hq,hcs,_,hcard,hcount,ha,_⟩ := h097
  obtain ⟨v,hv⟩ := placesAbove_nonempty (F := F) (NeZero.ne place)
  let v₀ : ↥(primesOverFinset place (𝓞 F)) := ⟨v,hv⟩
  have hn : (receivingPlaces F place).Nonempty :=
    ⟨_,(receivingIndex F place v₀).property⟩
  have hp := card_pos.mpr hn
  have hc' := Nat.choose_pos hcs
  have hf : 0 < Fintype.card (FullGrid (Fin n) N) := Fintype.card_pos
  have bound : 1 < q^c := by
    have hprod := Nat.mul_pos (Nat.mul_pos
      (Nat.add_pos_left hp (Fintype.card (InfinitePlace F))) hf) hc'
    omega
  have hc : 0 < c := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at bound
    omega
  have hq' : 1 < q := by
    by_contra! h
    rw [show q = 1 by omega,one_pow] at bound
    omega
  have size : Fintype.card (Option (Fin n) → Fin n → ZMod N) = M * M^n := by
    rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,pow_succ']
  have dim : 0 < n := by
    by_contra! hz
    have zero : n = 0 := by omega
    have one : M = 1 := by unfold M; rw [Fintype.card_fun,Fintype.card_fin,zero,pow_zero]
    rw [size,one,one_pow,one_mul] at hcard
    have := Nat.mul_pos (hc.trans_le hcs) (hc.trans_le hcs)
    omega
  refine ⟨hn,⟨v₀,mem_univ _⟩,hq',hc,dim,?_⟩
  intro w x j y col fibre D
  have unit (t : Fin n → ZMod N) : (fibre t).card = M^n :=
    n9ShearColumnCount (b w) x j t
  have count : D.card * M^n = (univ.filter fun a => col a ∈ D).card := by
    rw [← sum_card_fiberwise_eq_card_filter univ D col]
    change _ = ∑ t ∈ D, (fibre t).card
    simp only [unit,sum_const,smul_eq_mul]
  have subset : (univ.filter fun a => col a ∈ D) ⊆
      (univ.filter fun a => ¬ accept w (y a)) := by
    intro a h
    have miss : ¬ ∃ z, col z = col a ∧ accept w (y z) :=
      (mem_filter.mp (mem_filter.mp h).2).2
    exact mem_filter.mpr ⟨mem_univ _,fun h => miss ⟨a,rfl,h⟩⟩
  have budget : q * D.card ≤ M := by
    have pos : 0 < M := Fintype.card_pos
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pos n)
    rw [mul_assoc,count,mul_comm q,← size]
    exact (Nat.mul_le_mul_right q (card_le_card subset)).trans (ha w x)
  refine ⟨fun t => ⟨unit t,?_⟩,budget,?_⟩
  · rw [card_filter_add_card_filter_not,unit]
  intro bad small
  by_contra h
  have cover : univ ⊆ bad ∪ D := by
    intro t _
    by_cases ht : t ∈ bad
    · exact mem_union_left _ ht
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rintro ⟨a,he,ok⟩
    exact h ⟨a,ok,fun ha => ht (he ▸ ha)⟩
  have le : M ≤ bad.card + D.card :=
    (show M = (univ : Finset (Fin n → ZMod N)).card from card_univ.symm).le.trans
      ((card_le_card cover).trans (card_union_le _ _))
  have := Nat.mul_le_mul_left q le
  rw [mul_add] at this
  omega

#print axioms n9AcceptedColumnFibres
end Q484.Main
