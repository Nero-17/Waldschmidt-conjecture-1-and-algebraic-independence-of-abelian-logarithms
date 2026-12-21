import JAHNSevenPlane

namespace Q484.Curve

theorem n7_joint_plane_witness
    {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [CharZero K]
    (t : K) (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1) (φ : K →+* L)
    {V : Type*} [AddCommGroup V] [Module F V]
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    {ρ η : Type*} {a b : ℕ}
    (w : ρ → Fin a → Module.Dual F V) (z : η → Fin b → Module.Dual F V)
    (P : Submodule L (Fin a → L)) (Q : Submodule L (Fin b → L)) :
    ((∀ r i, φ (pull (w r i) D) = 0 ↔ pull (w r i) = 0) ∧
     (∀ s j, φ (pull (z s j) D) = 0 ↔ pull (z s j) = 0)) ∧
    (((∀ r, (fun i => φ (pull (w r i) D)) ∈
         ⨅ ℓ : P.dualAnnihilator, LinearMap.ker ℓ.val) ∧
      (∀ s, (fun j => φ (pull (z s j) D)) ∈
         ⨅ ℓ : Q.dualAnnihilator, LinearMap.ker ℓ.val)) ↔
     (Submodule.span L (Set.range (fun r i => φ (pull (w r i) D))) ≤ P ∧
      Submodule.span L (Set.range (fun s j => φ (pull (z s j) D))) ≤ Q)) := by
  obtain ⟨hw, hp⟩ := n7_hit_plane_common_kernel t ht h D hd φ pull w P
  obtain ⟨hz, hq⟩ := n7_hit_plane_common_kernel t ht h D hd φ pull z Q
  exact ⟨⟨hw, hz⟩, and_congr hp hq⟩

end Q484.Curve
