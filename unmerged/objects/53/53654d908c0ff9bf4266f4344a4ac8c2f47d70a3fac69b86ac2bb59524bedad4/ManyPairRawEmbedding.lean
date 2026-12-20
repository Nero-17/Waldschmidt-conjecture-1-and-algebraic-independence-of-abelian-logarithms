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
    ∃ τ : ∀ v : ↥(primesOverFinset place (𝓞 F)), receiveField F p place v →+* ℂ_[p],
    (∀ v a, ‖τ v a‖ = ‖a‖) ∧
    (∀ v a, τ v (algebraMap ℚ_[p] (receiveField F p place v) a) = algebraMap ℚ_[p] ℂ_[p] a) ∧
    ∃ _ : ∀ _ : ↥(primesOverFinset place (𝓞 F)), Algebra L ℂ_[p],
    ∃ σ : ∀ v : ↥(primesOverFinset place (𝓞 F)), F →ₐ[L] ℂ_[p],
    (∀ v x, τ v (algebraMap F (receiveField F p place v) x) = σ v x) ∧
    (∀ v x, ‖σ v x‖ = ‖algebraMap F (receiveField F p place v) x‖) := by
  have h (v : ↥(primesOverFinset place (𝓞 F))) :=
    Q484.Katz.entry77DenseLift (algebraMap ℚ ℚ_[p]) (algebraMap F (receiveField F p place v))
      (receive_dense F p place v) (algebraMap ℚ_[p] (receiveField F p place v))
      (algebraMap ℚ_[p] ℂ_[p]) (fun a => norm_algebraMap' _ a) (fun a => norm_algebraMap' _ a)
      (fun x => by simp)
  choose τ hτ ha using h
  let σ := fun v => (τ v).comp (algebraMap F (receiveField F p place v))
  let alg := fun v => ((σ v).comp (algebraMap L F)).toAlgebra
  exact ⟨τ,hτ,ha,alg,fun v => { σ v with commutes' := fun _ => rfl },fun _ _ => rfl,
    fun v x => hτ v _⟩
#print axioms manyPairRawEmbedding
end Q484.JointCrystal.ManyNodeVectorModel
