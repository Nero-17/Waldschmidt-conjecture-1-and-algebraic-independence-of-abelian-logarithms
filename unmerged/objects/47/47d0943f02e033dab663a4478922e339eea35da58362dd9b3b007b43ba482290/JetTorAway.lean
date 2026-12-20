import Q484.CrystalFull.JetMarkedOrbitTorAway
import Q484.JointCrystal.ManyNodeDoubleShiftGeometry
import Q484.JointCrystal.CurveBoxChartDecode
import Q484.HeightFull.MarkedFiniteCombine

namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection Q484.Height.MarkedUnit Q484.JointCrystal
open NumberField Q484.Local Q484.AddChange Q484.Crystal Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {I E A₀ A₁ F K : Type} {J : I → Type} [LinearOrder I]
  [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
  [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N n : ℕ} [NeZero N]

theorem jetTorAway (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (idx : Fin n ≃ Col I (PairIndex I))
    (W : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ : A₁ → (W.baseChange F).Point)
    (vec : (I ⊕ (Bool × Fin 2)) → F)
    {T : ∀ i, J i → Type} [∀ i k, AddCommGroup (T i k)]
    (pr : ∀ i k, T i k →+ A₁) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
    (sec : ∀ i k, A₁ → T i k) (hsec : ∀ i k a, pr i k (sec i k a) = a)
    (lift : ∀ i k, E →+ T i k)
    (aux : ∀ i, J i → Fin 3 → A₁)
    (v : FinitePlace F) (M : ℕ) (p d : ℝ)
    (param : ∀ i j, v (gridParameter W (φ (mark i j))) ≤ exp p ∧
      v ((gridParameter W (φ (mark i j)))⁻¹) ≤ exp p)
    (y : Fin n → ZMod N) :
    let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
    let tor := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    let dec := curveModelDecode N P₀ Q hQ basis β₀ β (y ∘ idx.symm)
    let z := curveModelMarked N P₀ dec.1
    let b := fun j => (dec.2.2 j).val
    let a := gridPhysical (J:=Labels J) (L:=F) W row.1.val N
      (fun i => φ (combined (base z) (fun _ => b) i))
      (fun i j => φ (marks mark i j)) vec (tor row.1 z (fun _ => b))
    (Good (base row.2.1) mark →
      (∀ i k, ∀ w ∈ slopeWindow (mark i k) (aux i k), base row.2.1 i+w ≠ 0 →
        v (markedX (φ (base row.2.1 i+w))) ≤ exp (2*log ((v ((M*N:ℕ):F))⁻¹))) →
      ∀ i k, let t := tor row.1 row.2.1 row.2.2 i k
             log (max 1 (max (v t) (v (t⁻¹)))) ≤ 66*d+14*log ((v ((M*N:ℕ):F))⁻¹)) →
    Good (base z) mark →
    (∀ i k, ∀ w ∈ slopeWindow (mark i k) (aux i k), base z i+w ≠ 0 ∧
      v (markedX (φ (base z i+w))) ≤ exp (2*log ((v ((M*N:ℕ):F))⁻¹))) →
    ∀ i k, ∃ u t : F, a.Y i k = u*t ∧ v u ≤ exp p ∧ v (u⁻¹) ≤ exp p ∧
      log (max 1 (max (v t) (v (t⁻¹)))) ≤ 66*d+14*log ((v ((M*N:ℕ):F))⁻¹) := by
  intro row tor dec z b a bound good win
  have hz : z = row.2.1 := by
    let t := (columnSplit I N (y ∘ idx.symm)).1
    exact curveModelMarked_coordinates P₀ Q hQ t.1 (basis.symm t.2)
  rw [hz] at good win
  have ht := bound good (fun i k w hw _ => (win i k w hw).2)
  rintro (i|i) k
  · change J i at k
    refine ⟨gridParameter W (φ (mark i k)), tor row.1 row.2.1 row.2.2 (.inl i) k,
      ?_, (param i k).1, (param i k).2, ht (.inl i) k⟩
    change gridParameter W (φ (mark i k)) * tor row.1 z (fun _ => b) (.inl i) k = _
    rw [hz]
    rfl
  · exact Empty.elim k

#print axioms jetTorAway
end Q484.HeightFull
