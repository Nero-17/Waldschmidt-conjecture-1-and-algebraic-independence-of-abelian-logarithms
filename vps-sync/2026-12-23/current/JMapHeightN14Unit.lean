import Q484.Mixed.AnalyticMark
import Q484.Mixed.Density
open Q484.Local
open Q484.Geometry CategoryTheory NormedSpace Topology
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem n14_unit {K F T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    {p : ℕ} [hp : Fact p.Prime] [CompleteSpace F]
    [NormedAlgebra ℚ_[p] F] [IsScalarTower ℚ ℚ_[p] F]
    (hsmall : ‖(p : F)‖ < 1)
    (embed : K →+* F)
    (u : Kˣ) (hu : (u : K) = p) (a : T → Kˣ)
    (hind : independentModP u a)
    (d : ℕ) (hd : 0 < d) (V : Set F) (hv : V ∈ 𝓝 (0 : F)) :
    ∃ logp : Kˣ →* Multiplicative F, NormalizedLog p embed logp ∧
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ d ∣ k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ r : ℕ, 0 < r →
        DenseRange (fun n : ℤ => pointSupport A.variety
          (n • (r • E.project (fieldSource K) M.1)).toMul) ∧
        DenseRange (fun n : ℕ => chartPrime (K := K)
          (torusPoint (fun i => (M.2.toMul i ^ r) ^ (n+1))))) ∧
      ∀ i, (logp (M.2.toMul i)).toAdd ∈ V ∧
        exp (logp (M.2.toMul i)).toAdd = embed (M.2.toMul i : K) ∧
        logp (M.2.toMul i) = (logp (a i)) ^ (e * k) := by
  obtain ⟨logp,hlog,e,k,he,hk,hdv,v,M,hM,hD,hvP,hi,hm,hnear⟩ :=
    analytic_mark E milne R dense hsmall embed u hu a hind d hd V hv
  refine ⟨logp,hlog,e,k,he,hk,hdv,v,M,hM,hD,hvP,hi,hm,?_,hnear⟩
  intro r hr
  refine ⟨dense_multiple A milne _ hD r hr,?_⟩
  rw [hm]
  simpa only [pow_mul] using normalized_torus_support_dense
    (⊥ : Subgroup Kˣ) (Subgroup.zpowers u) (fun i => a i ^ e)
    (fun i => u ^ v i) hvP hi (k*r) (Nat.mul_pos hk hr)
end Q484.Mixed
