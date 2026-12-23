import N14ActualCDJoint
import Q484.Mixed.Residue
import Q484.Readout.Kummer
namespace Q484.Mixed
open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

theorem n14ActualCDShearRows {K T : Type} [Field K] [Fintype T]
    {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left]
    (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (M : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) M.1).toMul))
    (u : Kˣ) (a : T → Kˣ) (v : T → ℤ) (e k : ℕ) (hk : 0 < k)
    (hv : ∀ i, u ^ v i ∈ Subgroup.zpowers u)
    (hind : ∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈
      (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0)
    (units : M.2.toMul = fun i => (a i ^ e / u ^ v i) ^ k)
    (r : ℕ) (hr : 0 < r) {Ω : Type} [Field Ω] [Algebra K Ω]
    (cd : ∃ c : ℕ, 0 < c ∧ SchemeRemond E T (r • M.1, r • M.2) c Ω) :
    ∃ c : ℕ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N] (ℓ : ℕ), ℓ.Prime → ∀ hd : ℓ ∣ N, ¬ ℓ ∣ c →
      ∀ q : productPoints A T Ω,
        N • q = extendMarked A T (E.project (fieldSource K) (r • M.1), r • M.2) →
      ∀ (J : Type) (label : (J → ZMod N) →+ productPoints A T Ω) (u₀ : J → ZMod ℓ),
      ∃ σ : Ω ≃ₐ[K] Ω, ∃ v₀ : J → ZMod N,
        (fun i => ZMod.castHom hd (ZMod ℓ) (v₀ i)) = u₀ ∧
        (∀ (j : ℕ) (w : J → ZMod N) (S : J → J → ZMod N),
          act A T σ (j • q + label w) = j • q + label (w + j • v₀) ∧
          ∀ i, act A T σ (label (S i)) = label (S i)) ∧
        (Nonempty T → ∀ ζ : Ωˣ, ζ ^ N = 1 → σ (ζ : Ω) = (ζ : Ω)) ∧
        (IsEmpty T → ∀ w, (label w).2 = 0) := by
  obtain ⟨c,hc,_,joint⟩ := n14ActualCDJoint E milne M dense u a v e k hk hv hind units r hr cd
  refine ⟨c,hc,?_⟩
  intro N hN ℓ hp hd hn q hq J label u₀
  let : NeZero ℓ := ⟨hp.ne_zero⟩
  obtain ⟨b,hb⟩ := scaled_residue_lift hd (hp.coprime_iff_not_dvd.mpr hn).symm u₀
  have hl : ∀ w, N • label w = 0 := by
    intro w
    rw [← map_nsmul]
    have hw : N • w = 0 := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    rw [hw, map_zero]
  obtain ⟨σ,shift,fixed,roots,empty⟩ := joint N (NeZero.pos N) q hq
    (J → ZMod N) label hl (label b) (hl b)
  refine ⟨σ,c • b,hb,?_,roots,empty⟩
  intro j w S
  refine ⟨?_,fun i => (fixed (S i)).1⟩
  rw [map_add, map_nsmul, shift, (fixed w).1, nsmul_add, map_add label,
    map_nsmul label, map_nsmul label]
  ac_rfl

#print axioms n14ActualCDShearRows
end Q484.Mixed
