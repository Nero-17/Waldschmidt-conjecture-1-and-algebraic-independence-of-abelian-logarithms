import JMapBridgeN22EtaleLabelUniqueSection
import Q484.CrystalFull.JetManyFramesLong

namespace Q484.CrystalFull
open MvPowerSeries Matrix IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve.Affine
variable {σ ι τ F K R : Type} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]
    [DecidableEq K] [HenselianLocalRing (PowerSeries R)]
    [DecidableEq (ResidueField (PowerSeries R))]
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- N24tail 在选定五系数路径后调用 n24EtaleSameLabelTail，再把同一 e 和界交给 N24jets。
由原几何框架消去 frames（其中 a.B = M u e），由 N22 分裂模型消去 D 至 nt
以及两端 map 等式，由原标记截面消去 v、hv 和 JetMarkedSection 见证。 -/
theorem n24EtaleSameLabelTail (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) 
    (M : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K)
    (frames : ∀ s, JetManyFrames (σ:=σ) φ (A s) (B s) (h s) i ρ N (M s)) :
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (l n : ℕ) [Fact l.Prime] [CharP (ResidueField (PowerSeries R)) l],
    ¬ l ∣ n →
    ∀ (C U : τ → Fin 5 → R),
    let O := PowerSeries R
    let W := fun t => (jetModelFive (C t) (U t)).map
      (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom
    let a₁ := fun t => (W t).a₁
    let a₃ := fun t => (W t).a₃
    let b₂ := fun t => (W t).b₂
    let z₀ := i.comp PowerSeries.constantCoeff
    ∀ (E₀ E₁ : ι → WeierstrassCurve K),
    (∀ j, (W (c j)).map z₀ = E₀ j) → (∀ j, (W (c j)).map e = E₁ j) →
    ∀ (D : ι → Type) [∀ j, CommRing (D j)] [∀ j, Algebra O (D j)]
      [∀ j, Module.Finite O (D j)] [∀ j, Algebra.Etale O (D j)],
    (∀ j, Module.finrank O (D j) + 1 = n^2) →
    ∀ (X Y : ∀ j, D j),
    (∀ j (k : Type) [Field k] [DecidableEq k] [Algebra O k],
      ∃ g : (D j →ₐ[O] k) ≃ {P : ((W (c j)).map (algebraMap O k)).toAffine.Point // n • P = 0 ∧ P ≠ 0},
        ∀ f : D j →ₐ[O] k, f (X j) = affineCoords _ (g f).val false ∧ f (Y j) = affineCoords _ (g f).val true) →
    let k := ResidueField O
    let Z := fun j => ((W (c j)).map (algebraMap O k)).toAffine
    ∀ g : ∀ j, (D j →ₐ[O] k) ≃ {P : (Z j).Point // n • P = 0 ∧ P ≠ 0},
    (∀ j (f : D j →ₐ[O] k), f (X j) = affineCoords _ (g j f).val false ∧ f (Y j) = affineCoords _ (g j f).val true) →
    ∀ (T : ∀ j, (Z j).Point) (ht : ∀ j, n • T j = 0) (nt : ∀ j, T j ≠ 0),
    let lab := fun j => (g j).symm ⟨T j, ht j, nt j⟩
    ∃ (s : ∀ j, D j →ₐ[O] O) (P : ∀ j, (E₀ j).toAffine.Point) (Q : ∀ j, (E₁ j).toAffine.Point),
    let x := fun j => s j (X j)
    let y := fun j => s j (Y j)
    (∀ j z, residue O (s j z) = lab j z) ∧
    (∀ j, n • P j = 0 ∧ P j ≠ 0 ∧ n • Q j = 0 ∧ Q j ≠ 0 ∧
      z₀ (x j) = affineCoords _ (P j) false ∧ z₀ (y j) = affineCoords _ (P j) true ∧
      e (x j) = affineCoords _ (Q j) false ∧ e (y j) = affineCoords _ (Q j) true ∧
      HasSum (fun m => i (PowerSeries.coeff m (x j)) * (φ u)^m) (affineCoords _ (Q j) false) ∧
      HasSum (fun m => i (PowerSeries.coeff m (y j)) * (φ u)^m) (affineCoords _ (Q j) true)) ∧
    ∀ v : ∀ j, D j →ₐ[O] O, (∀ j z, residue O (v j z) = lab j z) →
    v = s ∧
    ∀ (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
      (b : ι → PowerSeries R),
    ( ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (v j (X j)) (v j (Y j)) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)) →
    ( ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β))  ∧
    ∀ (J H : ℕ) (d : σ →₀ ℕ), d.degree < J → ∀ (f : MvPolynomial (ι × Fin 3) F)
      (ξ : ι → σ → Fin 2 → K), (∀ j t k, ‖ξ j t k‖ ≤ N) →
    let atP := fun j : ι × Fin 3 =>
      ![affineCoords _ (P j.1) false + z₀ (b₂ (c j.1))/12,
        2*affineCoords _ (P j.1) true + z₀ (a₁ (c j.1))*affineCoords _ (P j.1) false + z₀ (a₃ (c j.1)),
        z₀ (b j.1) + z₀ (a₁ (c j.1))/2] j.2
    let atQ := fun j : ι × Fin 3 =>
      ![affineCoords _ (Q j.1) false + e (b₂ (c j.1))/12,
        2*affineCoords _ (Q j.1) true + e (a₁ (c j.1))*affineCoords _ (Q j.1) false + e (a₃ (c j.1)),
        e (b j.1) + e (a₁ (c j.1))/2] j.2
    let T := jetPointFamily (atP)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => M (c j) u e *ᵥ ξ j k)
    let S := jetPointFamily (atQ)
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r
  obtain ⟨E,hE⟩ := jetManyFrames_long φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄ M frames
  refine ⟨E, fun u hu => ?_⟩
  obtain ⟨e,ex,es,tail⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
  intro l n _ _ prime C U O W a₁ a₃ b₂ z₀ E₀ E₁ center target D _ _ _ _ rank X Y reps k Z g xy T ht nt lab
  have allj := fun j => n22EtaleLabelUniqueSection l n prime (C (c j)) (U (c j)) i (φ u)
    e es (E₀ j) (E₁ j) (center j) (target j) (D j) (rank j) (X j) (Y j)
    (reps j) (g j) (xy j) (T j) (ht j) (nt j)
  choose s hs rest using fun j => (allj j).2
  choose P Q data using fun j => (rest j).2.2
  refine ⟨s,P,Q,?_⟩
  intro x y
  refine ⟨hs,?_,?_⟩
  · intro j
    obtain ⟨a,b,c',d',xp,yp,xq,yq,sx,sy,_⟩ := data j
    exact ⟨a,b,c',d',xp,yp,xq,yq,sx,sy⟩
  intro v hv
  have ev : v = s := funext fun j => (allj j).1.unique (hv j) (hs j)
  refine ⟨ev,?_⟩
  subst v
  intro Ω G _ _ _ _ b mark
  refine ⟨mark,?_⟩
  intro J H d hj f ξ hξ atP atQ
  have eqP : jetManyLongAt c z₀ a₁ a₃ b₂ x y b = atP := by
    funext j
    obtain ⟨_,_,_,_,xp,yp,_⟩ := data j.1
    change z₀ (x j.1) = _ at xp
    change z₀ (y j.1) = _ at yp
    unfold jetManyLongAt jetLongAt
    rw [xp,yp]
  have eqQ : jetManyLongAt c e a₁ a₃ b₂ x y b = atQ := by
    funext j
    obtain ⟨_,_,_,_,_,_,xq,yq,_⟩ := data j.1
    change e (x j.1) = _ at xq
    change e (y j.1) = _ at yq
    unfold jetManyLongAt jetLongAt
    rw [xq,yq]
  rw [← eqP, ← eqQ]
  exact tail Ω G a₁ a₃ b₂ x y b J H d hj f ξ mark hξ

#print axioms n24EtaleSameLabelTail
end Q484.CrystalFull
