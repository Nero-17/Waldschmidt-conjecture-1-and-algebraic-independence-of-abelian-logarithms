import Q484.HeightFull.Rank61SingleReceiveActual
import Q484.HeightFull.MarkedParameterReceive
import Q484.HeightComplex.PoleTorus
import Q484.HeightComplex.PoleOrbit
namespace Q484.JointCrystal
open Q484.Local Q484.Division Q484.Crystal Q484.Height.MarkedProjection NumberField Finset IsDedekindDomain
open Q484.Height Q484.HeightFull Q484.Height.MarkedUnit Q484.Height.SigmaPeriods WeierstrassCurve.Affine
open scoped Classical NumberField
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {I F K L Z A₀ A₁ : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup Z] [AddCommGroup A₀] [AddCommGroup A₁]
    {d N : ℕ} [NeZero N] {J : I → Type} [∀ i, Fintype (J i)]
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I
local notation "Grid" => (Fin d → ZMod N)
local notation "Idx" => I ⊕ (Bool × Fin 2)

open Q484.HeightGrid
theorem actualChainJoinReceive (idx : Fin d ≃ Col I (PairIndex I))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    (g₂ g₃ : Bool → K) (M : Bool → WeierstrassCurve F) [∀ i, (M i).IsElliptic]
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (h1 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₁ = 0)
    (h2 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₂ = 0)
    (h3 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₃ = 0)
    (h4 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₄ = -(M i).c₄/48)
    (h6 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₆ = -(M i).c₆/864)
    (a1 : ∀ i v, ‖σ v (M i).a₁‖ ≤ 1) (a2 : ∀ i v, ‖σ v (M i).a₂‖ ≤ 1)
    (a3 : ∀ i v, ‖σ v (M i).a₃‖ ≤ 1) (a4 : ∀ i v, ‖σ v (M i).a₄‖ ≤ 1)
    (a6 : ∀ i v, ‖σ v (M i).a₆‖ ≤ 1)
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, J i → A₁)
    (u t : ∀ i, J i → K) (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
    (C : ℝ) (hc : 0 ≤ C) (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j))‖ ≤ Real.exp C)
    (marksBound : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => J i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j))‖ ≤ Real.exp C)
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    {T : ∀ i, J i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (lift : ∀ i j, Z →+ T i j)
    (aux : ∀ i, J i → Fin 3 → A₁) (H D : ℝ)
    (par : ∀ v i j, let x := σ v (gridParameter (markedShort (g₂ true) (g₃ true)) (φ₁ (mark i j)))
                    ‖x‖ ≤ Real.exp H ∧ ‖x⁻¹‖ ≤ Real.exp H)
    (localBound : ∀ v (y : Grid),
      let w := hpOrbitInput Q basis β₁ idx (Multiplicative.ofAdd y)
      let c := hpMarkedTor pr κ sec hsec (fun i j => lift i j) w.1 w.2.1 w.2.2
      Good (fun i => base i w.2.1) mark →
      ∀ i j, (∀ a ∈ slopeWindow (mark i j) (aux i j), base i w.2.1 + a ≠ 0 →
          ‖σ v (markedX (φ₁ (base i w.2.1 + a)))‖ ≤ (p:ℝ)^12) →
      ‖σ v (c (.inl i) j)‖ ≤ Real.exp (66*D)*(p:ℝ)^84 ∧
      ‖(σ v (c (.inl i) j))⁻¹‖ ≤ Real.exp (66*D)*(p:ℝ)^84) :
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    let recv := receivingPlaces F place
    let emb := fun v : ↥recv => σ ((receivingIndex F place).symm v)
    let π := manyNodeReceiveBlock I
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    ∃ bad : ↥recv → Blk → ZMod N → Finset Vec,
      (∀ v b r, (bad v b r).card ≤ 1 + 15 * ∑ i, Fintype.card (J i)) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ∀ j, ‖emb v ((a y).Y i j)‖ ≤ Real.exp (H+66*D+84*Real.log p) ∧
          ‖emb v (((a y).Y i j)⁻¹)‖ ≤ Real.exp (H+66*D+84*Real.log p) := by
  intro tor recv emb π ok a
  let f := fun v => (σ v).toRingHom
  have cut (v : ↥recv) (i : I) (r : ZMod N) := manyNodeReceiveCurve p (g₂ true) (g₃ true) f φ₁ inj₁ (M true)
    (h1 true) (h2 true) (h3 true) (h4 true) (h6 true)
    (a1 true) (a2 true) (a3 true) (a4 true) (a6 true) cop β₁ ((receivingIndex F place).symm v)
    (r.val • base i Q) (Equiv.neg Vec) (mark i) (aux i) (u i) (t i) (hn i) (hu i) (ht i) C hc hp
    (marksBound i _)
  choose bad card run using cut
  refine ⟨fun v b r => Sum.elim (fun i => bad v i r) (fun _ => ∅) b, ?_, ?_⟩
  · rintro v (i|j) r
    · exact (card v i r).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (single_le_sum (f:=fun i => Fintype.card (J i)) (fun _ _ => Nat.zero_le _) (mem_univ i))) _)
    · exact Nat.zero_le _
  rintro v y hy (i|l) hz j
  · let w := hpOrbitInput Q basis β₁ idx (Multiplicative.ofAdd y)
    let dec := curveModelDecode N P₀ Q hQ basis β₀ β₁ (y ∘ idx.symm)
    let z := curveModelMarked N P₀ dec.1
    let a₀ := fun j => (dec.2.1 j).val
    let a₁ := fun j => (dec.2.2 j).val
    have he : z = w.2.1 := by
      let t := (columnSplit I N (y ∘ idx.symm)).1
      exact curveModelMarked_coordinates P₀ Q hQ t.1 (basis.symm t.2)
    have good : Good (fun k => base k z) mark := hy.1
    rw [he] at good
    let v₀ := (receivingIndex F place).symm v
    have ht := localBound v₀ y good i j (by
      intro x hx _
      have eq := curveBoxDecode_marked P₀ Q hQ idx basis β₀ β₁ base proj y i
      rw [← he,show base i z = _ from eq]
      exact ((run v i (y (idx.symm .scalar)) (curveBoxPair idx (.inl i) y) hz).2.2.2.2 j x hx).2)
    let W := markedShort (g₂ true) (g₃ true)
    letI : ∀ l, Fintype (Labels J l) := fun l => by
      cases l with
      | inl k => exact inferInstanceAs (Fintype (J k))
      | inr k => exact inferInstanceAs (Fintype Empty)
    refine markedParameterReceiveY (J:=Labels J) W (y (idx.symm .scalar)).val N
      (fun l => φ₁ (combined (fun k => base k z) (fun _ => a₁) l))
      (fun l j => φ₁ (marks mark l j)) (vec (y (idx.symm .scalar)) z a₀ a₁)
      (tor (y (idx.symm .scalar)) z a₀ a₁) (f v₀) (.inl i) j D p H
      (by exact_mod_cast (Fact.out : p.Prime).pos) (par v₀ i j) ?_
    rw [he]
    exact ht
  · exact Empty.elim j
#print axioms actualChainJoinReceive
end Q484.JointCrystal
