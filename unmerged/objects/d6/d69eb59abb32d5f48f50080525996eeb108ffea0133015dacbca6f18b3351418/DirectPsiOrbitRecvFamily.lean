import Q484.HeightComplex.RankJetActual
import Q484.SignedFull.DirectPsiManyGeneratorPoint
import Q484.HeightFull.RankArchTorusBase
import Q484.HeightFull.RankArchTorusRow
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
open Q484.HeightDisk Q484.Signed.Direct
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
variable {I F K G : Type} [LinearOrder I] {B : PsiAxis I → Type} [∀ i, AddCommGroup (B i)] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : ∀ i, killedBy N (B i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B i → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "OrbitY" => Multiplicative (Fin d → ZMod N)

section
variable (basis : killedBy N G ≃+ TorsionCoords I N) {H : I → Type} [∀ i, AddCommGroup (H i)] (row : ∀ i, G →+ H i) (ι : ∀ i : I, B (.inl i) →+ H i)
    (ht : ∀ (a : TorsionCoords I N) (i : I),
      row i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)

include ht in
theorem rankFamilyRow_avoid
    (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B (.inl i)) => ι i z.val)) (hN : 4 < N * N)
    (j : PairIndex I) (S : Finset G) (hs : S.card ≤ 4) :
    ∃ a, ∀ b ∈ S, row j.val.1 (a+b) ≠ 0 := by
  let emb : ZMod N × ZMod N → H j.val.1 := fun z => ι j.val.1 ((β (.inl j.val.1)).symm z).val
  have hi : Function.Injective emb := (hinj j.val.1).comp (β (.inl j.val.1)).symm.injective
  have hc : (S.image (fun b => -row j.val.1 b)).card <
      (Finset.univ.image emb).card := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_prod,
      ZMod.card]
    exact lt_of_le_of_lt (Finset.card_image_le.trans hs) hN
  obtain ⟨w,hw,hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(basis.symm (fun _ => z,0)).val,?_⟩
  intro b hb he
  rw [map_add,ht] at he
  exact hw' (Finset.mem_image.mpr ⟨b,hb,(eq_neg_of_add_eq_zero_left he).symm⟩)

include ht in
theorem rankFamilyRow_shift (Q : G) (r : Row)
    (hq : ∀ i, row i Q = ι i ((β (.inl i)).symm (r i)).val)
    (c : Cent) (f : Row → Cent) (y : Multiplicative (Fin d → ZMod N)) (i : I) :
    let shift := rankArchShift e r c (fun _ a _ => f a)
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let u := (columnSplit I N ((shift y).toAdd ∘ e.symm)).1
    row i (t.1.val • Q + (basis.symm t.2).val) = ι i ((β (.inl i)).symm (u.2.1 i)).val := by
  dsimp only
  rw [rankArchShift_split, map_add, map_nsmul, hq, ht]
  let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
  change t.1.val • ι i ((β (.inl i)).symm (r i)).val + ι i ((β (.inl i)).symm (t.2.1 i)).val =
    ι i ((β (.inl i)).symm (t.2.1 i + t.1 • r i)).val
  have h : t.1 • r i = t.1.val • r i := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]
  rw [h,map_add,map_nsmul,AddSubgroup.coe_add,AddSubgroup.coe_nsmul,map_add,map_nsmul,add_comm]


end
theorem rankFamilyMarked (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (row : ∀ i, G →+ H i) (ι : ∀ i : I, B (.inl i) →+ H i)
    (ht : ∀ (a : Row × Cent) (i : I), row i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)
    (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B (.inl i)) => ι i z.val)) (hN : 4 < N * N)
    (hR : ∀ i, row i R = 0)
    (ρ : J → G → F) (V : J → G → K)
    (nz : ∀ j a, row j.val.1 a ≠ 0 → σ (ρ j a) / V j a ≠ 0)
    (law : ∀ j a b, row j.val.1 a ≠ 0 → row j.val.1 b ≠ 0 → row j.val.1 (a+b) ≠ 0 →
      σ (ρ j (a+b)) / V j (a+b) = σ (ρ j a) / V j a * (σ (ρ j b) / V j b))
    (base : ∀ j, ∃ a, row j.val.1 a ≠ 0 ∧ 
      σ (ρ j (R+a)) / V j (R+a) = NormedSpace.exp (gamma j) * (σ (ρ j a) / V j a))
    (axis : ∀ b j, ∃ a, row j.val.1 a ≠ 0 ∧ 
      ρ j ((basis.symm (0,b)).val+a) = ((root (b j)).val.toMul : F) * ρ j a ∧
      V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : OrbitY) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenManyGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    row j.val.1 g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  let good (j : J) (g : G) := row j.val.1 g ≠ 0
  have avoid := rankFamilyRow_avoid β basis row ι ht hinj hN
  obtain ⟨χ,hχ⟩ := MarkedUnit.rankArchTorusCharacterGood good avoid
    (fun j a => σ (ρ j a) / V j a) nz law
  refine rankArchTorusReceiveOrbit e (β (.inr (.inl 0))) (coord (.inr (.inl 0))) σ root p hpN n gamma hg (n • R) Q hQ basis good avoid ρ V nz law ?_ ?_ r
  · intro j
    obtain ⟨a,ha,he⟩ := base j
    have plus (u : G) (hu : good j u) : good j (R+u) := by
      change row j.val.1 (R+u) ≠ 0
      rw [map_add,hR,zero_add]
      exact hu
    have mul (u : G) : ((χ j (R+u)).toMul : K) = ((χ j R).toMul : K) * ((χ j u).toMul : K) := by
      rw [map_add]; rfl
    have val : ((χ j R).toMul : K) = NormedSpace.exp (gamma j) := by
      apply mul_right_cancel₀ (nz j a ha)
      rw [← he, ← hχ j (R+a) (plus a ha), ← hχ j a ha, mul]
    refine rankArchTorusBaseRadius p n (gamma j) (hg j) R a (good j) (fun u => σ (ρ j u) / V j u) ha ?_
    intro u hu
    refine ⟨plus u hu,?_⟩
    rw [← hχ j (R+u) (plus u hu), ← hχ j u hu, mul,val]
  · intro b j
    obtain ⟨a,ha,hρ,hV⟩ := axis b j
    refine ⟨a,ha,?_,hρ,hV⟩
    change row j.val.1 ((basis.symm (0,b)).val+a) ≠ 0
    rw [map_add,ht]
    simp only [Pi.zero_apply,map_zero,AddSubgroup.coe_zero,zero_add]; exact ha
theorem rankFamilyJoint (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (row : ∀ i, G →+ H i) (ι : ∀ i : I, B (.inl i) →+ H i)
    (ht : ∀ (a : Row × Cent) (i : I), row i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)
    (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B (.inl i)) => ι i z.val)) (hN : 4 < N * N)
    (hR : ∀ i, row i R = 0)
    (ρ : J → G → F) (V : J → G → K)
    (laws : ∀ j,
      (∀ u, row j.val.1 u ≠ 0 → σ (ρ j u) / V j u ≠ 0) ∧
      (∀ u t, row j.val.1 u ≠ 0 → row j.val.1 t ≠ 0 → row j.val.1 (u+t) ≠ 0 →
        σ (ρ j (u+t)) / V j (u+t) = σ (ρ j u) / V j u * (σ (ρ j t) / V j t)) ∧
      ∃ u, row j.val.1 u ≠ 0 ∧ σ (ρ j (R+u)) / V j (R+u) =
        NormedSpace.exp (gamma j) * (σ (ρ j u) / V j u))
    (axis : ∀ b j a, ρ j (a+(basis.symm (0,b)).val) = ρ j a * ((root (b j)).val.toMul : F))
    (invariant : ∀ b j a, row j.val.1 a ≠ 0 → V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) (hq : ∀ i, row i Q = ι i ((β (.inl i)).symm (r i)).val) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : OrbitY) (i : I), row i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) =
      ι i (chosenManyGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧
    ∀ (y : OrbitY) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenManyGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    row j.val.1 g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  have hm := rankFamilyMarked e β coord σ root p hpN n gamma hg R Q hQ basis row ι ht hinj
    hN hR ρ V (fun j => (laws j).1) (fun j => (laws j).2.1) (fun j => (laws j).2.2) (by
    intro b j
    obtain ⟨a,ha,_⟩ := (laws j).2.2
    exact ⟨a,ha,by rw [add_comm,axis,mul_comm],invariant b j a ha⟩) r
  obtain ⟨c,f,h⟩ := hm
  exact ⟨c,f,fun y i => rankFamilyRow_shift e β basis row ι ht Q r hq c f y i,h⟩
theorem rankArchTorusJetFamily (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j : J, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (row : ∀ i, G →+ H i) (ι : ∀ i : I, B (.inl i) →+ H i)
    (ht : ∀ (a : Row × Cent) (i : I), row i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)
    (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B (.inl i)) => ι i z.val)) (hN : 4 < N * N)
    (hR : ∀ i, row i R = 0)
    (ρ : J → G → F) (V : J → G → K)
    (laws : ∀ j : J,
      (∀ u, row j.val.1 u ≠ 0 → σ (ρ j u) / V j u ≠ 0) ∧
      (∀ u t, row j.val.1 u ≠ 0 → row j.val.1 t ≠ 0 → row j.val.1 (u+t) ≠ 0 →
        σ (ρ j (u+t)) / V j (u+t) = σ (ρ j u) / V j u * (σ (ρ j t) / V j t)) ∧
      ∃ u, row j.val.1 u ≠ 0 ∧ σ (ρ j (R+u)) / V j (R+u) =
        NormedSpace.exp (gamma j) * (σ (ρ j u) / V j u))
    (axis : ∀ b j a, ρ j (a+(basis.symm (0,b)).val) = ρ j a * ((root (b j)).val.toMul : F))
    (invariant : ∀ b j a, row j.val.1 a ≠ 0 → V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) (hq : ∀ i, row i Q = ι i ((β (.inl i)).symm (r i)).val) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : OrbitY) (i : I), row i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) =
      ι i (chosenManyGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧

    ∀ (a : OrbitY),
    let x := chosenManyGeneratorPoint e β coord (fun v => ((root v).val.toMul : F)) (shift a)
    let g := orbitMarkedPoint Q basis (a.toAdd ∘ e.symm)
    ∀ (g₂ : I ⊕ (Fin 2 ⊕ Fin 2) → F) (z : MarkParam I J → K) (c t : I → F)
      (S : I → PowerSeries F) (D : I → PowerSeries K) (y : I → Fin 3 → K)
      (hz : ∀ j : J, z (.inl (.inr j)) = gamma j) (hn : ∀ j : J, row j.val.1 g ≠ 0),
    ∀ (hs : ∀ i, PowerSeries.map σ (S i) = scalarSeries (D i))
    (hg₂ : ∀ i, ‖σ (g₂ i) / 2‖ ≤ ((p:ℝ)^3)^3)
    (bounds : ∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)
    
    (hv : ∀ j : J, V j g = hValue (initialH (D (j.val.1)) (y (j.val.1) 0) (y (j.val.1) 1) (y (j.val.1) 2) (σ (g₂ (.inl (j.val.1)))))
      (z (.inl (.inl (j.val.2,0)))))
    (chord : ∀ j : J,
      let a := (σ (c (j.val.2)))⁻¹
      let v := σ (t (j.val.2))
      let q := z (.inl (.inl (j.val.2,0)))
      let X := y (j.val.1) 0
      let Y := y (j.val.1) 1
      let B := y (j.val.1) 2
      let U := jetShift (initialX X Y B (σ (g₂ (.inl (j.val.1))))) q 0
      let W := jetShift (initialY X Y B (σ (g₂ (.inl (j.val.1))))) q 0
      Y^2 - 4*X^3 + 2*(σ (g₂ (.inl (j.val.1)))/2)*X = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (j.val.1)))/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ (g₂ (.inl (j.val.1))))) q 0 0 = B - z (.inr (j.val.2)) - (Y-v)/(2*(X-a))),
    ∀ j : J,
      let a := (σ (c (j.val.2)))⁻¹
      let v := σ (t (j.val.2))
      let q := z (.inl (.inl (j.val.2,0)))
      let r := σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))
      ∃ X₀ Y₀ b : ℕ → K,
      let l := (Y₀ 0-v)/(2*(X₀ 0-a))
      let X₁ := l^2-X₀ 0-a
      HJet X₀ Y₀ b (σ (g₂ (.inl (j.val.1)))) ∧ y (j.val.1) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ (g₂ (.inl (j.val.1)))/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (j.val.1)))/2)*a ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ (S (j.val.1)) * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j g) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (j.val.2)) - l := by

  obtain ⟨c₀,f,hrow,htor⟩ := rankFamilyJoint e β coord σ root p hpN n gamma hg R Q hQ basis
    row ι ht hinj hN hR ρ V laws axis invariant r hq
  refine ⟨c₀,f,hrow,?_⟩
  intro a x g g₂ z c t S D y hz hn hs hg₂ bounds hv chord
  refine rankJetManyActual p x σ n g₂ z c t (fun j : PairIndex I => j.val.1)
    (fun j => j.val.2) S D y (fun j => ρ j g) hs hg₂ bounds (fun j => V j g) hv ?_ chord
  intro j
  rw [hz]
  exact htor a j (hn j)
#print axioms rankArchTorusJetFamily
end
end Q484.HeightGrid


