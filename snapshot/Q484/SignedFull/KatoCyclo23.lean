import Q484.SignedFull.KatoLimitCor23
namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 3200000 in
theorem katoCyclo23 (p : ℕ) [Fact p.Prime] {Δ M : Type*}
    [Group Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ₀ M] [ContinuousSMul Γ₀ M]
    (χ : Γ₀ →* Δ) (hχ : Continuous χ)
    (onto : ∀ n, Function.Surjective (χ.comp (cyclotomicLayer p n).subtype)) :
    let π := fun n => χ.comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (c : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (cyclotomicLayer p n) M)
      (C : katoCompatible22 u →+ katoCompatible22 d),
        (∀ a n, (C a).val n = c n (a.val n)) ∧
        ∀ n, ∃ (s : Δ → cyclotomicLayer p n) (hs : ∀ x, π n (s x) = x),
          ∀ a (f : (π n).ker → M), a.val = QuotientAddGroup.mk f →
            (c n a).val = QuotientAddGroup.mk (katoTransfer22 (π n) s hs f) := by
  classical
  intro π
  let N := fun n => (cyclotomicLayer p (n+1)).comap (cyclotomicLayer p n).subtype
  let B := fun n => (cyclotomicLayer p n) ⧸ N n
  let ρ := fun n => QuotientGroup.mk' (N n)
  letI : ∀ n, Finite (B n) := fun n => (katoAdjacent23 p n).1
  letI : ∀ n, Fintype (B n) := fun n => Fintype.ofFinite _
  letI : ∀ n, IsClosed ((N n) : Set (cyclotomicLayer p n)) :=
    fun n => (cyclotomicLayer_closed p (n+1)).preimage continuous_subtype_val
  have disc (n : ℕ) : DiscreteTopology (B n) := by
    haveI : (N n).Normal := inferInstance
    haveI : IsClosed ((N n) : Set (cyclotomicLayer p n)) := by infer_instance
    exact inferInstance
  letI : ∀ n, DiscreteTopology (B n) := disc
  have hρ (n : ℕ) : Continuous (ρ n) := continuous_quot_mk
  have hπ (n : ℕ) : Continuous (π n) := hχ.comp continuous_subtype_val
  choose e ce _ ev using fun n => (katoAdjacent23 p n).2
  have he (n : ℕ) (x : (ρ n).ker) : π (n+1) (e n x) = π n x :=
    congrArg χ (ev n x)
  have act (n : ℕ) (x : (ρ n).ker) (m : M) : e n x • m = (x : cyclotomicLayer p n) • m :=
    congrArg (fun g : Γ₀ => g • m) (ev n x)
  have lift (n : ℕ) (x : Δ) : ∃ z : (ρ n).ker, π n z = x := by
    obtain ⟨y,hy⟩ := onto (n+1) x
    refine ⟨(e n).symm y, ?_⟩
    rw [← he, MulEquiv.apply_symm_apply]
    exact hy
  choose s hs using lift
  have lift' (n : ℕ) (y : B n) : ∃ z : (π n).ker, ρ n z = y := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (N n) y
    refine ⟨⟨g * (s n (π n g) : cyclotomicLayer p n)⁻¹, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
    · change ρ n (g * (s n (π n g) : cyclotomicLayer p n)⁻¹) = y
      rw [map_mul, map_inv, show ρ n (s n (π n g)) = 1 from (s n _).property,
        inv_one, mul_one]
      exact hg
  choose t ht using lift'
  choose d u hd hu using fun n => katoStep23 (M := M) (π n) (ρ n) (π (n+1))
    (e n) (he n) (hρ n) (ce n) (act n) (t n) (ht n)
  choose _ c _ _ hc _ using fun n => katoHTraceStrong23 (M := M) (π n)
    (fun x => (s n x : cyclotomicLayer p n)) (hs n) (hπ n)
  obtain ⟨C,hC⟩ := katoLimitCor23 π ρ hπ e he act s hs t ht c d u hc hd hu
  exact ⟨d,u,c,C,hC,fun n => ⟨_,hs n,hc n⟩⟩

#print axioms katoCyclo23
end Q484.Signed
