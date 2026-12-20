import Q484.Katz.Entry77DenseLift
import Q484.Division.ReceivePadic
import Q484.CrystalFull.JetModelSeriesChar
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField IsDedekindDomain Q484.Division Q484.CrystalFull Q484.Crystal IsLocalRing
variable {L : Type} [Field L] [NumberField L] (F : Type) [Field F] [NumberField F] [Algebra L F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
set_option backward.isDefEq.respectTransparency true
theorem manyPairRawEmbedding :

    let V := ↥(primesOverFinset place (𝓞 F))
    ∃ (K : V → Type) (_ : ∀ v, NontriviallyNormedField (K v))
      (_ : ∀ v, CharZero (K v)) (_ : ∀ v, CompleteSpace (K v))
      (_ : ∀ v, IsUltrametricDist (K v)) (_ : ∀ v, IsAlgClosed (K v))
      (_ : ∀ v, NormedAlgebra ℚ_[p] (K v)) (_ : ∀ v, Algebra L (K v))
      (τ : ∀ v, receiveField F p place v →+* K v) (σ : ∀ v, F →ₐ[L] K v),
    (∀ v a, ‖τ v a‖ = ‖a‖) ∧
    (∀ v a, τ v (algebraMap ℚ_[p] (receiveField F p place v) a) = algebraMap ℚ_[p] (K v) a) ∧
    (∀ v x, τ v (algebraMap F (receiveField F p place v) x) = σ v x) ∧
    (∀ v x, ‖σ v x‖ = ‖algebraMap F (receiveField F p place v) x‖) := by
  intro V
  have h (v : ↥(primesOverFinset place (𝓞 F))) :=
    Q484.Katz.entry77DenseLift (algebraMap ℚ ℚ_[p]) (algebraMap F (receiveField F p place v))
      (receive_dense F p place v) (algebraMap ℚ_[p] (receiveField F p place v))
      (algebraMap ℚ_[p] ℂ_[p]) (fun a => norm_algebraMap' _ a) (fun a => norm_algebraMap' _ a)
      (fun x => by simp)
  choose τ hτ ha using h
  let σ := fun v => (τ v).comp (algebraMap F (receiveField F p place v))
  let alg := fun v => ((σ v).comp (algebraMap L F)).toAlgebra

  refine ⟨fun _ => ℂ_[p],fun _ => inferInstance,fun _ => inferInstance,fun _ => inferInstance,
    fun _ => inferInstance,fun _ => inferInstance,fun _ => inferInstance,alg,τ,?_,hτ,ha,?_,?_⟩
  · intro v
    letI : Algebra L ℂ_[p] := alg v
    exact { σ v with commutes' := fun _ => rfl }
  · exact fun _ _ => rfl
  · exact fun v x => hτ v _
#print axioms manyPairRawEmbedding
end Q484.JointCrystal.ManyNodeVectorModel

