import Q484.CMGrid25.Physical
import Q484.CMGrid25.ModelPhysical
import Q484.Signed.CMResidual
import Q484.Eight3.PhysicalFrame

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmModelFramePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 8000000 in
theorem cm_model_residual_grids {I : Type} [Nonempty I] [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (frame : ((Σ i, ι i) → K) → MarkIndex (Σ i, ι i) (PairIndex (Σ i, ι i)) → K)
    (physical : IsPhysicalCMFrame W p K F E' D g hg ha' h1' h3' v frame)
    (supply :
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∀ m : ℕ, 0 < m →
      ∀ d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (R i).good (m • w) (d i w)) →
        let P := fun a : Σ i, ι i => (D a.1).isog.φ
          (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2))
        let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
        ∀ S : (Σ i, ι i) → Fˣ, ∀ A y : PairIndex (Σ i, ι i) → Fˣ,
          (∀ a, ((S a : F) : K) = cmFibreS E' (P a)) →
          (∀ i (a c : ι i), (A ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)) : F) =
            d i (v i a + v i c)) →
          (∀ e, e.val.1.1 ≠ e.val.2.1 → ((A e : F) : K) = cmFibreS E' (P e.val.1 + P e.val.2)) →
          (∀ e, ((y e : F) : K) = cmFibreS E' (P e.val.2) * ((A e : F) : K) /
            ((d e.val.1.1 (v e.val.1.1 e.val.1.2) : K) * (d e.val.2.1 (v e.val.2.1 e.val.2.2) : K))) →
          ∀ B : IntermediateField ℚ K, NumberField B → E'.a₂ ∈ B →
          ∀ (V : WeierstrassCurve.Affine B) (eq : V.baseChange K = E'.toAffine)
            (T : (Σ i, ι i) → V.Point), V.IsElliptic →
            (∀ j, (eq ▸ weierstrassBasePoint V K (T j) : E'.toAffine.Point) = P j) →
          ∀ (sB dB : (Σ i, ι i) → Bˣ) (aB yB : PairIndex (Σ i, ι i) → Bˣ),
            (∀ a, ((sB a : B) : K) = ((S a : F) : K)) →
            (∀ a, ((dB a : B) : K) = (d a.1 (v a.1 a.2) : K)) →
            (∀ e, ((aB e : B) : K) = ((A e : F) : K)) →
            (∀ e, ((yB e : B) : K) = ((y e : F) : K)) →
            (∀ a : Σ i, ι i, d a.1 (v a.1 a.2) ≠ 0) →
            (∀ e, yB e * (dB e.val.1 * dB e.val.2) = sB e.val.2 * aB e) →
          ∃ (chi : (Σ i, ι i) → K) (U : Matrix (Fin 2) (Fin 2) ℂ) (e n : ℂ) (u : (Σ i, ι i) → ℂ × ℂ) (z : PairIndex (Σ i, ι i) → ℂ), n ≠ 0 ∧ U.det ≠ 0 ∧
            CMResiduals (fun e : PairIndex (Σ i, ι i) => e.val.1)
              (fun e => e.val.2) e n U u z
              (projectMarks (cmReceivingFrame g
                (bernardiSum (sigma_formal_chart_exists E' h1' h3').choose) Q chi
                (fun a => ((S a : F) : K)) (fun a => (d a.1 (v a.1 a.2) : K))
                (fun e => ((A e : F) : K)) (E'.a₂ / 3)))) :
    ∃ chi U, HasMarkedGrids U (frame chi) := by
  apply cm_physical_residual_grids W p K F E' D g hg ha' h1' h3' v frame physical
  intro R m hm d good P Q S A y hs ha hcross hy
  let δ := fun a : Σ i, ι i => d a.1 (v a.1 a.2)
  have nzK (u : Fˣ) : ((u : F) : K) ≠ 0 :=
    fun h => u.ne_zero (Subtype.ext h)
  have dn (a : Σ i, ι i) : δ a ≠ 0 := by
    intro h
    let e := (pairIndexEquiv (Σ i, ι i)).symm s(a,a)
    have endpoints : e.val.1 = a ∧ e.val.2 = a := by
      have he : s(e.val.1,e.val.2) = s(a,a) :=
        (pairIndexEquiv (Σ i, ι i)).apply_symm_apply _
      rcases Sym2.eq_iff.mp he with h' | h' <;> exact h'
    apply nzK (y e)
    have z := hy e
    change ((y e : F) : K) = _ / ((δ e.val.1 : K) * (δ e.val.2 : K)) at z
    simpa only [endpoints.1, h, Subfield.coe_zero, zero_mul, div_zero] using z
  let extra : Set F := {⟨E'.a₂,ha'⟩} ∪ Set.range (fun a => (S a : F)) ∪
    Set.range δ ∪ Set.range (fun e => (A e : F)) ∪ Set.range (fun e => (y e : F))
  have fin : extra.Finite :=
    ((((Set.finite_singleton _).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)
  obtain ⟨B,hB,inc,V,eq,T,hV,hT⟩ := cm_physical_model W p K F E' D ha' h1' h3' v m extra fin
  have b2 : E'.a₂ ∈ B := inc ⟨E'.a₂,ha'⟩ (by simp [extra])
  let unitB (x : F) (hx : x ∈ extra) (hn : x ≠ 0) : Bˣ :=
    Units.mk0 (⟨(x : K),inc x hx⟩ : B) (fun h => hn (Subtype.ext (congrArg (fun b : B => (b : K)) h)))
  let sB := fun a => unitB (S a) (by simp [extra]) (S a).ne_zero
  let dB := fun a => unitB (δ a) (by simp [extra]) (dn a)
  let aB := fun e => unitB (A e) (by simp [extra]) (A e).ne_zero
  let yB := fun e => unitB (y e) (by simp [extra]) (y e).ne_zero
  refine supply m hm d good S A y hs ha hcross hy B hB b2 V eq T hV hT
    sB dB aB yB (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) dn ?_
  intro e
  apply Units.ext
  apply Subtype.ext
  change ((y e : F) : K) * ((δ e.val.1 : K) * (δ e.val.2 : K)) =
    ((S e.val.2 : F) : K) * ((A e : F) : K)
  rw [hs]
  exact (eq_div_iff (mul_ne_zero (nzK (Units.mk0 _ (dn e.val.1)))
    (nzK (Units.mk0 _ (dn e.val.2))))).mp (hy e)

end Q484.Signed

