import Q484.SignedFull.KatoLimitAction23
import Q484.SignedFull.KatoLimitCor23
import Q484.SignedFull.KatoTowerTrace23
namespace Q484.Signed

set_option maxHeartbeats 6000000 in
theorem katoFullLimitAction23 {G B : ℕ → Type*} {Δ M : Type*} [∀ n, Group (G n)]
    [∀ n, Group (B n)] [∀ n, Fintype (B n)] [Group Δ] [Fintype Δ]
    [TopologicalSpace Δ] [DiscreteTopology Δ] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M]
    [∀ n, DistribMulAction (G n) M] [∀ n, TopologicalSpace (G n)]
    [∀ n, IsTopologicalGroup (G n)] [∀ n, ContinuousSMul (G n) M]
    (π : ∀ n, G n →* Δ) (ρ : ∀ n, G n →* B n) (hπ : ∀ n, Continuous (π n))
    (e : ∀ n, (ρ n).ker ≃* G (n+1))
    (he : ∀ n (x : (ρ n).ker), π (n+1) (e n x) = π n x)
    (act : ∀ n x (m : M), e n x • m = (x : G n) • m)
    (s : ∀ n, Δ → (ρ n).ker) (hs : ∀ n x, π n (s n x) = x)
    (t : ∀ n, B n → (π n).ker) (ht : ∀ n y, ρ n (t n y) = y)
    (d : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
    (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
    (hd : ∀ n a (f : G (n+1) → M), a.val = QuotientAddGroup.mk f →
      (d n a).val = QuotientAddGroup.mk
        (katoTransfer22 (ρ n) (fun y => (t n y : G n)) (ht n) (fun x => f (e n x))))
    (hu : ∀ n a (f : (π (n+1)).ker → M), a.val = QuotientAddGroup.mk f →
      (u n a).val = QuotientAddGroup.mk (katoTransfer22 ((ρ n).comp (π n).ker.subtype) (t n) (ht n)
        (fun x => f (katoUpper23 (π n) (ρ n) (π (n+1)) (e n) (he n) x)))) :
    ∃       (c : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (G n) M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (G n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : Δ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
        (∀ b n, (C b).val n = c n (b.val n)) ∧
        (∀ b, A 1 b = b) ∧ (∀ x y b, A (x*y) b = A x (A y b)) ∧
        (∀ b, R (C b) = ∑ x : Δ, A x b) ∧ (∀ b, C (R b) = Fintype.card Δ • b) ∧
        ∀ n, ∃ (s : Δ → G n) (hs : ∀ x, π n (s x) = x),
          (∀ b (f : (π n).ker → M), b.val = QuotientAddGroup.mk f →
            (c n b).val = QuotientAddGroup.mk (katoTransfer22 (π n) s hs f)) ∧
          (∀ (b : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d) (f : G n → M), (b.val n).val = QuotientAddGroup.mk f →
            ((R b).val n).val = QuotientAddGroup.mk (fun v : (π n).ker => f v)) ∧
          (∀ x (b : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u) (f : (π n).ker → M), (b.val n).val = QuotientAddGroup.mk f →
            ((A x b).val n).val = QuotientAddGroup.mk (katoConjCochain22 (π n) (s x) f)) := by
  classical
  choose r c a hr hc ha tr deg using fun n => katoHTraceStrong23 (M := M) (π n)
    (fun x => (s n x : G n)) (hs n) (hπ n)
  obtain ⟨C,hC⟩ := katoLimitCor23 π ρ hπ e he act s hs t ht c d u hc hd hu
  obtain ⟨R,A,hR,hA,one,mul⟩ := katoLimitAction23 π ρ e he act
    (fun n x => (s n x : G n)) hs t ht d u hd hu r a hr ha
  obtain ⟨trace,degree⟩ := katoTowerTrace23 R C A r c a hR hC hA tr deg
  refine ⟨c,C,R,A,hC,one,mul,trace,degree,?_⟩
  intro n
  refine ⟨_,hs n,hc n,?_,?_⟩
  · intro b f h
    rw [hR]
    exact hr n _ f h
  · intro x b f h
    rw [hA]
    exact ha n x _ f h

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 6500000 in
theorem katoCycloAction23 (p : ℕ) [Fact p.Prime] {Δ M : Type*}
    [Group Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ₀ M] [ContinuousSMul Γ₀ M]
    (χ : Γ₀ →* Δ) (hχ : Continuous χ)
    (onto : ∀ n, Function.Surjective (χ.comp (cyclotomicLayer p n).subtype)) :
    let π := fun n => χ.comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (c : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (cyclotomicLayer p n) M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : Δ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
        (∀ b n, (C b).val n = c n (b.val n)) ∧
        (∀ b, A 1 b = b) ∧ (∀ x y b, A (x*y) b = A x (A y b)) ∧
        (∀ b, R (C b) = ∑ x : Δ, A x b) ∧ (∀ b, C (R b) = Fintype.card Δ • b) ∧
        ∀ n, ∃ (s : Δ → cyclotomicLayer p n) (hs : ∀ x, π n (s x) = x),
          (∀ b (f : (π n).ker → M), b.val = QuotientAddGroup.mk f →
            (c n b).val = QuotientAddGroup.mk (katoTransfer22 (π n) s hs f)) ∧
          (∀ (b : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d) (f : cyclotomicLayer p n → M), (b.val n).val = QuotientAddGroup.mk f →
            ((R b).val n).val = QuotientAddGroup.mk (fun v : (π n).ker => f v)) ∧
          (∀ x (b : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u) (f : (π n).ker → M), (b.val n).val = QuotientAddGroup.mk f →
            ((A x b).val n).val = QuotientAddGroup.mk (katoConjCochain22 (π n) (s x) f)) := by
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
  exact ⟨d,u,katoFullLimitAction23 (G := fun n => ↥(cyclotomicLayer p n))
    (B := B) (M := M) π ρ hπ e he act s hs t ht d u hd hu⟩

#print axioms katoCycloAction23
end Q484.Signed