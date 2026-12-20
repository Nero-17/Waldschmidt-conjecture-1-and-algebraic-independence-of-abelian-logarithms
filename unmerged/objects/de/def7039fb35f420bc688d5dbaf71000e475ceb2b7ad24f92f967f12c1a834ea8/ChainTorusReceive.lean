import Q484.SingleCrystal.ChainTorusSlice
import Q484.JointCrystal.ManyNodeReceiveDisk
import Q484.HeightFull.MarkedParameterReceive
import Q484.HeightFull.MarkedUnitSigmaReceiveFamily
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.MarkedUnit Q484.Crystal Finset
open Q484.HeightGrid Q484.Height.SigmaPeriods Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {I J V B F L Cp : Type} [Fintype I] [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)]
    [AddCommGroup B] [Field F] [CharZero F] [Field L] [NumberField L] [Algebra L F] [DecidableEq F]
    [NontriviallyNormedField Cp] [CharZero Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    {d N : ℕ} [NeZero N] (idx : Fin d ≃ Col I J)
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Grid" => (Fin d → ZMod N)
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels K

theorem chainTorusReceive (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (g₂ g₃ : L) (σ : V → F →+* Cp) (aff : B →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (a3 : ∀ v, ‖σ v M.a₃‖ ≤ 1) (a4 : ∀ v, ‖σ v M.a₄‖ ≤ 1)
    (a6 : ∀ v, ‖σ v M.a₆‖ ≤ 1) (cop : ¬p ∣ N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (base : Grid → I → B) (start : I → ZMod N → B) (perm : I → Equiv.Perm Vec)
    (row : ∀ y i, base y i = start i (y (idx.symm .scalar)) +
      curveBoxTorsion β (perm i (curveBoxPair idx (.inl i) y)))
    (mark : ∀ i, K i → B) (aux : ∀ i, K i → Fin 3 → B)
    (ok : Grid → Prop) (a : Grid → Values (F:=F) Lab) (tor : Grid → ∀ i, K i → F)
    (he : ∀ y, ok y → ∀ i k, (a y).Y (.inl i) k =
      gridParameter (markedShort g₂ g₃) (aff (mark i k)) * tor y i k)
    (block : Idx → CurveBoxBlock I) (hblock : ∀ i, block (.inl i) = .inl i)
    (D H : ℝ)
    (par : ∀ v i k, ‖σ v (gridParameter (markedShort g₂ g₃) (aff (mark i k)))‖ ≤ exp H ∧
      ‖(σ v (gridParameter (markedShort g₂ g₃) (aff (mark i k))))⁻¹‖ ≤ exp H)
    (works : ∀ v y, ok y → ∀ i k,
      (∀ w ∈ slopeWindow (mark i k) (aux i k),
        ‖σ v (markedX (aff (base y i + w)))‖ ≤ (p:ℝ)^12) →
      ‖σ v (tor y i k)‖ ≤ exp (66*D)*(p:ℝ)^84 ∧ ‖(σ v (tor y i k))⁻¹‖ ≤ exp (66*D)*(p:ℝ)^84) :
    ∃ bad : V → CurveBoxBlock I → ZMod N → Finset Vec,
      (∀ v b r, (bad v b r).card ≤ 15 * ∑ i, Fintype.card (K i)) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (block i) y ∉ bad v (block i) (y (idx.symm .scalar)) →
        ∀ k, ‖σ v ((a y).Y i k)‖ ≤ exp (H+66*D+84*log p) ∧
          ‖σ v (((a y).Y i k)⁻¹)‖ ≤ exp (H+66*D+84*log p) := by
  have eq : markedX (E := (markedShort g₂ g₃).baseChange F) = gridAffineX (markedShort g₂ g₃) := by
    funext R
    cases R <;> rfl
  obtain ⟨bad,card,good⟩ := chainTorusSlice idx β base start perm row mark aux
    (fun v z => z ≠ 0 ∧ ‖σ v (gridAffineX (markedShort g₂ g₃) (aff z))‖ ≤ (p:ℝ)^12)
    (fun v Y window => manyNodeReceiveDisk p g₂ g₃ σ aff inj M h1 h2 h3 h4 h6 a1 a2 a3 a4 a6
      cop β v Y window (Equiv.refl _))
  refine ⟨bad,card,?_⟩
  rintro v y hy (i|i) h k
  · rw [hblock] at h
    change K i at k
    rw [he y hy i k]
    have hu := works v y hy i k (fun w hw => by rw [eq]; exact (good v y i h k w hw).2)
    exact markedParameterReceiveY (markedShort g₂ g₃) 0 N (fun _ => 0) (fun i j => aff (mark i j))
      (fun _ => 0) (tor y) (σ v) i k D p H (by exact_mod_cast hp.out.pos) (par v i k) hu
  · exact Empty.elim k

#print axioms chainTorusReceive
end Q484.JointCrystal

