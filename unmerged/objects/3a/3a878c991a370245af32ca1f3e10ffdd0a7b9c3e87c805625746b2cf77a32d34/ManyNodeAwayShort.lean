import Q484.JointCrystal.ManyNodeAwayModel
import Q484.HeightFull.OrbitShortAwayBase
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull NumberField
open scoped Classical
set_option maxHeartbeats 3000000
theorem manyNodeAwayShort {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) :
    ∃ M : ℕ, 0 < M ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [he : ((markedShort g₂ g₃).baseChange F).IsElliptic]
      (B : Type) [AddCommGroup B]
      (aff : B →+ WeierstrassCurve.Affine.Point ((markedShort g₂ g₃).baseChange F)),
      Function.Injective aff → ∀ (N : ℕ) [NeZero N] (v : FinitePlace F),
        ManyNodeAwayModel N (fun P => v (markedX (aff P)))
          (Real.exp (2 * Real.log ((v ((M*N:ℕ):F))⁻¹))) := by
  obtain ⟨M,hm,models⟩ := shortIntegralModels g₂ g₃
  refine ⟨M,hm,?_⟩
  intro F _ _ _
  have eq : (markedShort g₂ g₃).baseChange F =
      markedShort (algebraMap K F g₂) (algebraMap K F g₃) := by
    ext <;> simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]
  rw [eq]
  intro he B _ aff inj N _ v
  obtain ⟨L,hL,hu,hz,σ,hσ⟩ := orbitRealizations F
  obtain ⟨W,hW,h₁,h₂,h₃,ha,hb,emb,hi,hx,hn⟩ := models F B aff inj L σ hσ
  rw [(markedFiniteRadius F M N hm (NeZero.pos N)).2.2 v]
  intro base pt hp ht D
  exact manyNodeAwayBlock (W v) (h₁ v) (h₂ v) (h₃ v) (ha v) (hb v) (emb v)
    (hi v) base pt hp ht D _ _ _ (sq_nonneg _) (hn v N) (hx v)
#print axioms manyNodeAwayShort
end Q484.JointCrystal
