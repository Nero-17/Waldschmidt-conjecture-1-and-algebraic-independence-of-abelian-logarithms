import Q484.SignedDirection.InjectActualJoint
import Q484.SignedDirection.SpecialActualNormalize
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def SpecialShared82
    {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) : Prop :=
  ∀ {W Sha : Type} (hp₂ : 2 < p) (ap : ℤ) (hap : (p : ℤ) ∣ ap)
    [AddCommGroup W] [Module L W] [Nonempty Sha] [IsAlgClosed L]
    (hrank : 0 < rkMW)
    (d : L) (hd : d ≠ 0)
    (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ) (series : ℕ → W) (Z : Fin 2 → PowerSeries L) (F : Module.End L W)
    (coord : W ≃ₗ[L] (Fin 2 → L))
    {I : Type} (bad : Finset I) (tam : I → ℕ) (hc : ∀ i ∈ bad, 0 < tam i)
    (fin : Finite Sha)
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), series k = 0)
    (r : ℕ) (h g : PowerSeries ℤ_[p])
    (K : Type) [Field K] [CharZero K] [Algebra K L]
    {M D : Type} [AddCommGroup M] [AddCommGroup D]
    [Module (PowerSeries ℤ_[p]) M] (κ : M)
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (loc : M →+ D) (z : D)
    (clear : loc κ = (p ^ r : ℕ) • z)
    (regulator : D →+ (Fin 2 → PowerSeries L))
    {N : Type} [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (h₀ g₀ : PowerSeries ℤ_[p])
    (lenH₀ : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h₀)
    (lenG : HasElementaryCharacteristic N g)
    (lenG₀ : HasElementaryCharacteristic N g₀)
    (convolution : ∀ n : ℕ,
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff x.2 (PowerSeries.map φ h₀) • series x.1) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff x.2 (PowerSeries.map φ g₀) •
        coord.symm (signedRowCoeff x.1 (regulator (loc κ))))
    (reciprocity : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator z) j =
      acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j)
    , ∃ A : Fin 2 → PowerSeries L,
      (∀ i, A i * PowerSeries.map φ h = regulator (loc κ) i * PowerSeries.map φ g) ∧
      (∀ V' : Fin 2 → PowerSeries L,
       (∀ i, V' i * PowerSeries.map φ h = regulator (loc κ) i * PowerSeries.map φ g) → V' = A) ∧
    ∀ (ω : W)
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = ((ap : L)/(p : L)) • F ω - (1/(p : L)) • ω)
    (η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    , let reg := (regulatorPairing_exists (mordellLog q incl) (mordellHeight hhgt incl)
        ω η pair d hd pω pη pωη pηω ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)
        ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)).choose
    ∀
    (ac : ∀ (n₀ : ℕ) (C₀ : Matrix (Fin (finrank ℚ MW)) (Fin n₀) L) , (Function.Injective C₀.mulVec)
    → (∀ x, (fun i => (mordellLog q incl) ((mordell_basis Wq.Point base points lifted).choose i)) ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
      → Finite Sha →
      (C₀ᵀ * ((-2/d) • (Matrix.of fun i j => (mordellHeight hhgt incl) ((mordell_basis Wq.Point base points lifted).choose i) ((mordell_basis Wq.Point base points lifted).choose j))) * C₀).det ≠ 0 →
      ∃ u : ℤ_[p]ˣ, series (Fintype.card (Fin (finrank ℚ MW))) =
        ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ i ∈ bad, tam i) tors (incl (l (mordellGenerator p)).toAdd) (Fintype.card (Fin (finrank ℚ MW)))) •
          (((1-F)^2 : Module.End L W) reg))),
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      ∀ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) →
        ∀ U : Submodule ℚ MW, U ≠ ⊥ → ((∃ t : L, t ≠ 0 ∧ R U = t • w) ↔ U = ⊤)

theorem specialShared82
    {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hl : NormalizedLog p (RingHom.id ℚ_[p]) l)
    (hi : AlgebraicIndependent ℚ (directionEntries (mordellLog q incl) (mordellHeight hhgt incl)
      (mordellHeight_symm hhgt incl) (mordell_basis Wq.Point base points lifted).choose)) :
    SpecialShared82 Wq base points lifted incl q hhgt l := by
  intro W Sha hp₂ ap hap _ _ _ _ hrank d hd φ hφ series Z F coord I bad tam hc fin
    low r h g K _ _ _ M D _ _ _ κ lenH loc z clear regulator N _ _ h₀ g₀ lenH₀ lenG lenG₀
    convolution reciprocity
  obtain ⟨A,ha,unique,main⟩ := specialActualNormalize Wq base points lifted incl q hhgt hi
    (Sha := Sha) hp₂ ap hap l hl hrank d hd φ hφ series Z F coord bad tam hc fin low r h g
    K κ lenH loc z clear regulator h₀ g₀ lenH₀ lenG lenG₀ convolution reciprocity
  refine ⟨A,ha,unique,?_⟩
  intro ω hω hF hrel η e heω heη pair pω pη pωη pηω reg ac
  obtain ⟨n,van,nz,correct,scale,R₀,hR₀,_,_,test⟩ :=
    main ω hω hF hrel η e heω heη pair pω pη pωη pηω ac
  refine ⟨n,van,nz,correct,scale,?_⟩
  intro R hR
  have eq : R = R₀ := by
    funext U
    exact regulatorPairing.unique _ _ ω η pair (Module.finBasis ℚ U) 1 e heω heη d hd
      pω pη pωη pηω (hR U) (hR₀ U)
  rw [eq]
  exact test

#print axioms specialShared82
end Q484.Signed
namespace Q484.Signed
open Module PowerSeries Filter Topology Q484.Height Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical TensorProduct
local instance chosenSpecial82Prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem chosen_direction_special82 (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (lift : ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A)
    (e : ℚ_[p.val] → bernardiFibre W p)
    (he : Filter.map e (𝓝 0) = 𝓝 0)
    (ha : ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])))
    (ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p.val
      (bernardiActualX W p.val (e z)) (bernardiActualY W p.val (e z)))
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
      SeriesValue z (derivative (derivative (X*g))) u ∧
      complexChart.w z*(u*f z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q)
    [Fintype (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))] [DecidableEq (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))]
    (base : Basis (Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point)) ℤ ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (points : Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point) → (W.map (Int.castRingHom ℚ)).Point)
    (lifted : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (points i) = base i) :
    let P := fun i => points (finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point) i)
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      (∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m ∣ n → ∀ A,
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val (n • A)) / (n : ℚ_[p.val])) ∧
      (∀ q' : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val],
        (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
          q' A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) → q' = q) ∧
      ∃ hh : norm h, (∀ h', norm h' → h' = h) ∧
      ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
      ∀ (s : (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) → ℚ_[p.val]) (U : Matrix (Fin 2) (Fin 2) ℂ)
        (v : (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) → ℂ × ℂ) (Z : PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) → ℂ) (ε n : ℤ), n ≠ 0 → U.det ≠ 0 →
      let chi := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
        ((m : ℚ_[p.val]) * q (P i))
      let x := bernardiGridFrame l (bernardiSum (R₀ + C ((W.b₂ : ℚ_[p.val])/12))) bernardiX q P m chi s
      ChosenBatches (fun j : PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) => j.val.1) (fun j => j.val.2) ε n U v Z p.val x →
      ∀ {L : Type} [Field L] [CharZero L] (incl : ℚ_[p.val] →ₐ[ℚ] L),
        SimultaneousDirections82 (W.map (Int.castRingHom ℚ)) q incl hh base points lifted ∧
        SpecialShared82 (W.map (Int.castRingHom ℚ)) base points lifted incl q hh l := by
  intro P
  obtain ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,k,hk,indep⟩ :=
    chosen_direction_mordell W p hW lift e he ha a ht complexChart g cg dg f df hf hd curv fw base points lifted
  refine ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,k,hk,?_⟩
  intro m hm div s U v Z ε n hn hU chi frame data L _ _ incl
  have hi := indep m hm div s U v Z ε n hn hU data incl
  refine ⟨?_,
    specialShared82 _ base points lifted incl q hh l hl hi⟩
  intro W' _ _ ω η e' hω hη d' hd' pair pω pη pωη pηω
  exact DirectionInjectiveActual.simultaneous (W.map (Int.castRingHom ℚ)) q incl hh base points lifted
    (directionInjectiveActual _ q incl hh base points lifted hi) ω η e' hω hη d' hd' pair pω pη pωη pηω

#print axioms chosen_direction_special82
end Q484.Signed



namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem DirectionLocalFull.specialShared82
    {Wq : WeierstrassCurve.Affine ℚ} [Module.Finite ℤ Wq.Point]
    {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    {base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point)}
    {points : Fin (finrank ℤ Wq.Point) → Wq.Point}
    {lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i}
    {incl : ℚ_[p] →ₐ[ℚ] L} {q : Wq.Point →+ ℚ_[p]} {height localHeight : Wq.Point → ℚ_[p]}
    {hhgt : BernardiNormalized localHeight height}
    (full : DirectionLocalFull Wq base points lifted incl q hhgt)
    {l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]} (hl : NormalizedLog p (RingHom.id ℚ_[p]) l) :
    SpecialShared82 Wq base points lifted incl q hhgt l := by
  intro W Sha hp₂ ap hap _ _ _ _ hrank d hd φ hφ series Z F coord I bad tam hc fin
    low r h g K _ _ _ M D _ _ _ κ lenH loc z clear regulator N _ _ h₀ g₀ lenH₀ lenG lenG₀
    convolution reciprocity
  let V := directionVectorSeries coord series
  have arithmetic := directionVectorArithmetic coord series (regulator (loc κ))
    (PowerSeries.map φ h₀) (PowerSeries.map φ g₀) convolution
  obtain ⟨u,ha⟩ := directionCommonUnit φ κ lenH lenH₀ lenG lenG₀ V (regulator (loc κ)) arithmetic
  refine ⟨fun i => V i * PowerSeries.map φ (u : PowerSeries ℤ_[p]),ha,?_,?_⟩
  · intro V' eq
    funext i
    exact mul_right_cancel₀ (lenH.map_ne_zero hφ) ((eq i).trans (ha i).symm)
  intro ω hω hF hrel η e heω heη pair pω pη pωη pηω reg ac
  have raw := (regulatorPairing_exists (mordellLog q incl) (mordellHeight hhgt incl)
    ω η pair d hd pω pη pωη pηω ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)
    ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)).choose_spec
  have hh := lenH₀.map_ne_zero hφ
  have fraction := fraction_of_root_pair φ V Z h₀ g₀ r (signed_root_choice K L hp₂ hap)
    (signed_root_spec K L hp₂ hap).2.1 hh (by
      intro j
      rw [← reciprocity j]
      have scale (i : Fin 2) : regulator (loc κ) i =
          C (φ ((p : ℤ_[p]) ^ r)) * regulator z i := by
        rw [clear, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
        simp only [Nat.cast_pow, map_pow, map_natCast]
      simp only [acRootSeries, V]
      rw [add_mul, mul_assoc (C _) (directionVectorSeries coord series 1), arithmetic, arithmetic, scale, scale]
      ring)
  obtain ⟨n,van,nz,correct,scale,identify⟩ :=
    full (Sha := Sha) hp₂ ap hap l hl hrank d hd φ hφ V Z F reg coord bad tam hc fin
      (by
        intro n₀ C₀ inj ker fs det
        obtain ⟨v,hv⟩ := ac n₀ C₀ inj ker fs det
        exact ⟨v, by simp only [V, directionVectorCoeff, hv]⟩)
      (by intro k hk; simp only [V, directionVectorCoeff, low k hk, map_zero]) r h₀ g₀
      (algebraMap (PowerSeries L) (FractionRing (PowerSeries L))) (IsFractionRing.injective _ _)
      fraction (fun he => hh (by rw [he, map_zero])) ω hω hF hrel η e heω heη pair pω pη pωη pηω raw
  exact ⟨n,van,nz,correct,scale,fun R hR U hu =>
    identify (Module.finBasis ℚ U) hu (R U) 1 one_ne_zero (hR U)⟩

#print axioms DirectionLocalFull.specialShared82
end Q484.Signed
