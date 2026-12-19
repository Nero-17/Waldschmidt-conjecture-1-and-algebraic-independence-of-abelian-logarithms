import Q484.JointCrystal.ManyNodeAwayShort
import Q484.HeightFull.LongTorsionPoint
import Q484.HeightFull.MarkedPhysicalCurveFinite
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull NumberField Q484.Height.SigmaPeriods Q484.Local
open scoped Classical
set_option maxHeartbeats 3000000
theorem manyPairFiniteX {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) :
    ∃ M : ℕ, 0 < M ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [he : ((markedShort g₂ g₃).baseChange F).IsElliptic]
      (N : ℕ) [NeZero N] (v : FinitePlace F)
      (x : ((markedShort g₂ g₃).baseChange F).Point), x ≠ 0 → N • x = 0 →
      v (markedX x) ≤ Real.exp (2 * Real.log ((v ((M*N:ℕ):F))⁻¹)) := by
  obtain ⟨M,hm,models⟩ := shortIntegralModels g₂ g₃
  refine ⟨M,hm,?_⟩
  intro F _ _ _
  have eq : (markedShort g₂ g₃).baseChange F =
      markedShort (algebraMap K F g₂) (algebraMap K F g₃) := by
    ext <;> simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]
  rw [eq]
  intro he N _ v x hx ht
  obtain ⟨L,hL,hu,hz,σ,hσ⟩ := orbitRealizations F
  obtain ⟨W,hW,h₁,h₂,h₃,ha,hb,emb,hi,hx',hn⟩ := models F _ (AddMonoidHom.id _) (fun _ _ h => h) L σ hσ
  have he' : emb v x ≠ 0 := fun h => hx (hi v (h.trans (map_zero _).symm))
  have h := torsion_long_bound (W v) (by simp [h₁]) (by simp [h₂]) (by simp [h₃])
    (ha v) (hb v) _ he' N (by rw [← map_nsmul,ht,map_zero]) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [hn,one_div,← inv_pow] at h
  rw [(markedFiniteRadius F M N hm (NeZero.pos N)).2.2 v]
  exact (hx' v x hx).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

#print axioms manyPairFiniteX
end Q484.JointCrystal
