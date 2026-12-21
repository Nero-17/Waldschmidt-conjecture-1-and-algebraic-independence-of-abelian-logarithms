import JIsometricAppPlane
import JIsometricAppSingleton

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical

variable {𝕜 X : Type} [Field 𝕜]

theorem scalarValuePositive1454 {S : Type} [Fintype S] (Q : Scalar.OrdinarySystem 𝕜 S)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜) (hn : V ≠ 0) :
    0 < Q.value D V := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  have hv : V x ≠ 0 := hx
  have h := Q.pullback_le (D := fun _ => Unit) (E := D) (fun i _ => x i) V
  change Q.value (fun _ => Unit) (fun _ => V x) ≤ Q.value D V at h
  rw [Q.unit _ hv] at h
  exact zero_lt_one.trans_le h

theorem ordinaryFieldPlane1454 [CharZero 𝕜]
    (d : X → X → ℝ) (diag : ∀ x, d x x = 0)
    (f : ℝ × ℝ → X) (iso : ∀ a b, d (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ) (metric : ∀ a b, price {a,b} = d a b)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (binary : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) = price (p '' I))
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] [Nontrivial S] (p : S → X), Function.Injective p →
      ∃ (Q : Scalar.OrdinarySystem 𝕜 S) (t : ℝ), 0 ≤ t ∧
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2)) :
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S]
      (p : S → ℝ × ℝ), Function.Injective p →
      ∀ (I : Set S), I.Nonempty → ∀ (D : Type) [Fintype D] [Nonempty D],
        cost S (f ∘ p) (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) =
          δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2)) := by
  have mono : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ (D E : S → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
        (M : ∀ i, Matrix (D i) (E i) 𝕜) (V : (∀ i, E i) → 𝕜),
        V ≠ 0 → Scalar.contractSites M V ≠ 0 →
        cost S p D (Scalar.contractSites M V) ≤ cost S p E V := by
    intro S inst p hp D E fd fe M V hv hc
    rcases subsingleton_or_nontrivial S with hs | hs
    · letI := hs
      rw [collapse S p _ _ hc, collapse S p _ _ hv]
    · letI := hs
      obtain ⟨Q,t,ht,_,norm⟩ := systems S p hp
      rw [norm _ _ hc, norm _ _ hv]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (Real.log_le_log (scalarValuePositive1454 Q D _ hc) (Q.mono D E M V))
          (Real.log_nonneg (by norm_num))) ht
  have normal : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      0 < price (Set.range p) → ∃ Q : Scalar.OrdinarySystem 𝕜 S,
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
        cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2) := by
    intro S inst p hp ap
    rcases isEmpty_or_nonempty S with hs | hs
    · letI := hs
      let Q : Scalar.OrdinarySystem 𝕜 S :=
        { value := by intro D fin V; exact 1
          unit := by intros; rfl
          mono := by intros; exact le_rfl
          mult := by intros; simp }
      refine ⟨Q, ?_⟩
      intro D fin V hv
      rw [collapse S p D V hv]
      change 0 = price (Set.range p) * (Real.log 1 / Real.log 2)
      simp
    · letI := hs
      have hn : Scalar.fullDiagonal (𝕜 := 𝕜) (Set.univ : Set S) (Fin 2) ≠ 0 := by
        intro he
        have h := congrFun he (fun _ _ => 0)
        rw [Scalar.fullDiagonal, ite_eq_left ⟨0,fun _ _ => rfl⟩] at h
        exact one_ne_zero h
      have hb : cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p) := by
        have h := binary S p hp Set.univ Set.univ_nonempty
        rw [Set.image_univ] at h
        refine Eq.trans ?_ h
        exact congrArg (fun F : ∀ i : S, Fintype (i ∈ (Set.univ : Set S) → Fin 2) =>
          @cost S inst p (fun i => i ∈ (Set.univ : Set S) → Fin 2) F
            (Scalar.fullDiagonal Set.univ (Fin 2))) (Subsingleton.elim _ _)
      rcases subsingleton_or_nontrivial S with hsub | hnt
      · letI := hsub
        exact False.elim (ap.ne ((collapse S p _ _ hn).symm.trans hb))
      · letI := hnt
        obtain ⟨Q,t,ht,hq,norm⟩ := systems S p hp
        have hlog : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        have htPrice : t = price (Set.range p) := by
          calc
            t = t * (Real.log 2 / Real.log 2) := by rw [div_self hlog, mul_one]
            _ = _ := (congrArg (fun z : ℝ => t * (Real.log z / Real.log 2))
              hq.symm).trans ((norm _ _ hn).symm.trans hb)
        exact ⟨Q, by rw [← htPrice]; exact norm⟩
  obtain ⟨hper, hcost⟩ := isometricPlanePrice1444 d diag f iso price metric cost mono binary normal
  refine ⟨hper, ?_⟩
  intro S inst dec p hp I hi D fin ne
  rcases subsingleton_or_nontrivial S with hs | hs
  · letI := hs
    obtain ⟨i, hi'⟩ := hi
    have eqn : p '' I = {p i} := by
      ext y
      constructor
      · rintro ⟨j, _, rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg p (Subsingleton.elim j i))
      · intro hy
        exact ⟨i,hi',(Set.mem_singleton_iff.mp hy).symm⟩
    have hz : δ {p i} = 0 := by
      rw [← hper {p i} (Set.finite_singleton _) (Set.singleton_nonempty _), Set.image_singleton]
      simpa [diag] using metric (f (p i)) (f (p i))
    have hn : Scalar.fullDiagonal (𝕜 := 𝕜) I D ≠ 0 := by
      obtain ⟨u⟩ := ne
      intro he
      have h := congrFun he (fun _ _ => u)
      rw [Scalar.fullDiagonal, ite_eq_left ⟨u,fun _ _ => rfl⟩] at h
      exact one_ne_zero h
    rw [collapse S (f ∘ p) _ _ hn, eqn, hz, zero_mul]
  · letI := hs
    exact hcost S p hp I hi D

end Q484.Perimeter
