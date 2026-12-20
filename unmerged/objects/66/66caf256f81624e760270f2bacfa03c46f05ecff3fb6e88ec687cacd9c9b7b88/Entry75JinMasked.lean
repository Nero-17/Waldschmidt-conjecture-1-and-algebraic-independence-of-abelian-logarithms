import Q484.JointCrystal.Entry75JinUniformFrame
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2200000

section
variable {K I : Type} [NormedField K] [CharZero K] [DecidableEq K] [LinearOrder I] [Fintype I]
    (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (p : ℕ)

noncomputable def entry75JinMaskedPure (Q poles : I → Bs true) (y : Multiplicative (Fin d → ZMod N)) :
    CurveBoxBlock I → K :=
  if curveBoxPointKeep idx (labs false) (labs true) Q poles y.toAdd then
    entry75JinAtomicPure Ds Bs labs φs idx p Q y else 0
end

theorem entry75JinMaskedPlaces {I : Type} [LinearOrder I] [Fintype I]
    {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    let R := smoothR m
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] {W U K V : Type} [NormedField K] [CharZero K] [DecidableEq K]
      (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
      (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
      (φs : ∀ b, Bs b ≃+ (Ds b).Point) (p : ℕ) (Q poles : I → Bs true)
      (β : (Ds true).Point → K) (g₂ : K) (ix : I → V) (cut : ℕ)
      {L : W → Type} [∀ v, NormedField (L v)]
      (g : ∀ v, K →+* L v) (pt : ∀ v, V → L v)
      (compatible : W → (I → ZMod N × ZMod N) → Prop),
      let pure := entry75JinAtomicPure Ds Bs labs φs idx p Q
      let approx := entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut
      let δ := (((p:ℝ)^2)⁻¹)^(cut+1)
      (∀ v, ∃ r, compatible v r ∧
        ∀ (c : PairIndex I → ZMod N) (b : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
          (y : G),
        let w := rankArchShift idx r c (fun _ a _ => b a) y
        curveBoxPointKeep idx (labs false) (labs true) Q poles y.toAdd →
        curveBoxPointKeep idx (labs false) (labs true) 0 0 w.toAdd →
        ∀ j, localPair 1 δ (g v (pure y j))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx w j)))) →
      ∃ r : W → I → ZMod N × ZMod N, (∀ v, compatible v (r v)) ∧
      ∀ (c : W → PairIndex I → ZMod N)
        (b : W → (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      let shift := fun v => rankArchShift idx (r v) (c v) (fun _ a _ => b v a)
      ∃ except : W → U → Finset G,
        (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (g v (entry75JinMaskedPure Ds Bs labs φs idx p Q poles y w))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R^31 ≤ Fintype.card (JetIndex d J × G) := by
  filter_upwards [entry75JinAtomicDeletedTorsion idx 0] with m h
  intro k hk N R G _ W U K V _ _ _ Ds Bs _ labs φs p Q poles β g₂ ix cut L _ g pt compatible pure approx δ rows
  choose r hr ok using rows
  refine ⟨r,hr,?_⟩
  intro c b shift
  obtain ⟨except,keep,size⟩ := h k hk (U:=U) Multiplicative.toAdd shift (labs false)
    (labs true) Q poles (fun _ _ _ _ => ∅) (by simp)
  refine ⟨except,?_,size⟩
  intro v u y hy w
  have hkeep := keep v u y hy
  rw [entry75JinMaskedPure,if_pos hkeep.1]
  exact ok v (c v) (b v) y hkeep.1 hkeep.2.1 w
#print axioms entry75JinMaskedPlaces
end Q484.HeightGrid


namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
open Q484.Curve Q484.Main
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

set_option maxHeartbeats 4200000
open Filter Q484.Scales Q484.Smooth
theorem entry75JinMaskedAll (S : Entry75JinSelection g₂ g₃ D jin) :
    ∀ {I : Type} [LinearOrder I] [Fintype I] {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)),
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    ∀ {F : Type} [NormedField F] [CharZero F] [DecidableEq F] [Countable F]
    (Ds : Bool → WeierstrassCurve.Affine F) (Ms : Bool → WeierstrassCurve F)
    [∀ b, (Ms b).IsElliptic] [∀ b, (Ds b).IsElliptic]
    (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    (h₁ : ∀ b, (Ds b).a₁ = 0) (h₂ : ∀ b, (Ds b).a₂ = 0) (h₃ : ∀ b, (Ds b).a₃ = 0)
    (h₄ : ∀ b, (Ds b).a₄ = -(Ms b).c₄/48) (h₆ : ∀ b, (Ds b).a₆ = -(Ms b).c₆/864)
    (e : F →+* D) (same : ((Ds true).map e).toAffine = (markedShort g₂ g₃).baseChange D)
    [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N) (φs : ∀ b, Bs b ≃+ (Ds b).Point),
    ∃ β : (Ds true).Point → F, JetModelSlopeLaw (Ds true) (Ms true) (centerRestrict N
      (gridModelEquiv (Ms true).toAffine (Ds true) (h₁ true) (h₂ true) (h₃ true) (h₄ true) (h₆ true))) β ∧
    ∀ {U V G A : Type} [AddCommGroup G] (π : I → G →+ Bs true) (R Q : G) (_ : N • Q = R)
      (p : ℕ) [Fact p.Prime] (_ : ¬ p ∣ N) {L' : A → Type} [∀ v, NontriviallyNormedField (L' v)]
      [∀ v, CharZero (L' v)] [∀ v, CompleteSpace (L' v)] [∀ v, IsUltrametricDist (L' v)]
      [∀ v, NormedAlgebra ℚ_[p] (L' v)]
      (g : ∀ v, F →+* L' v) [∀ v, ((Ms true).map (g v)).IsElliptic]
      (W T : ∀ v, PowerSeries (L' v)) (ix : I → V) (pt : ∀ v, V → L' v) (cut : ℕ)
      (H : ∀ v, AddSubgroup ((Ms true).map (g v)).toAffine.Point)
      (param : ∀ v, parameterDisk p (L' v) ≃+ H v)
      (poles : I → Bs true),
    let inc := fun v => (rankArchDiskLong (Ds true) (g v) ((Ms true).map (g v)) (h₁ true) (h₂ true) (h₃ true)
      (by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄])
      (by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆])).comp (φs true).toAddMonoidHom
    (∀ v b, ‖g v (Ms b).a₁‖ ≤ 1 ∧ ‖g v (Ms b).a₂‖ ≤ 1 ∧ ‖g v (Ms b).a₃‖ ≤ 1 ∧
      ‖g v (Ms b).a₄‖ ≤ 1 ∧ ‖g v (Ms b).a₆‖ ≤ 1) →
    (∀ v, LongWEquation ((Ms true).map (g v)) (W v)) →
    (∀ v, PowerSeries.derivative ((PowerSeries.X : PowerSeries (L' v))*T v) = PowerSeries.subst ((PowerSeries.X : PowerSeries (L' v))*T v)
      (longField ((Ms true).map (g v)) (W v))) →
    (∀ v j, ‖pt v (ix j)‖ ≤ ((p:ℝ)^6)⁻¹) →
    (∀ v (q : parameterDisk p (L' v)), (param v q).val = longGroupPoint ((Ms true).map (g v)) (W v) (T v) q.val) →
    (∀ v j, inc v (π j R) = longGroupPoint ((Ms true).map (g v)) (W v) (T v) (pt v (ix j))) →
    let compatible := fun v (r : I → ZMod N × ZMod N) => ∀ j,
      rankArchTorusRow (π j) ((H v).comap (inc v)) Q = QuotientAddGroup.mk' ((H v).comap (inc v)) ((labs true).symm (r j)).val
    let G' := Multiplicative (Fin d → ZMod N)
    let pure := entry75JinMaskedPure Ds Bs labs φs idx p (fun j => π j Q) poles
    let approx := entry75JinAtomicApprox Ds Bs labs φs idx p β ((Ms true).c₄/12) ix cut
    let δ := (((p:ℝ)^2)⁻¹)^(cut+1)
    let R' := smoothR m
      ∃ r : A → I → ZMod N × ZMod N, (∀ v, compatible v (r v)) ∧
      ∀ (c : A → PairIndex I → ZMod N)
        (b : A → (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      let shift := fun v => rankArchShift idx (r v) (c v) (fun _ a _ => b v a)
      ∃ except : A → U → Finset G',
        (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (g v (pure y w))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G' / ⌊R'⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R'^31 ≤ Fintype.card (JetIndex d J × G') := by
  intro I _ _ d idx
  filter_upwards [entry75JinMaskedPlaces idx] with m rows
  intro k hk N F _ _ _ _ Ds Ms _ _ Bs _ h₁ h₂ h₃ h₄ h₆ e same _ labs φs
  obtain ⟨β,law⟩ := entry75JinShiftedSlope g₂ g₃ D jin Ds Ms Bs labs φs h₁ h₂ h₃ h₄ h₆ S e same
  refine ⟨β,law,?_⟩
  intro U V G A _ π R Q hQ p _ cop L' _ _ _ _ _ g _ W T ix pt cut H param poles inc integ hw flow hz he hR comp
  apply rows k hk (U:=U) Ds Bs labs φs p (fun i => π i Q) poles β ((Ms true).c₄/12) ix cut g pt comp
  intro v
  obtain ⟨r,hr,h⟩ := entry75JinShiftedLabel g₂ g₃ D jin Ds Ms Bs labs φs h₁ h₂ h₃ h₄ h₆ β law
    p (g v) S e same (Nat.pos_of_ne_zero (NeZero.ne _)) cop π R Q hQ idx (W v) (T v) (integ v)
    (hw v) (flow v) ix (pt v) cut (hz v) (H v) (param v) (he v) (hR v)
  exact ⟨r,hr,fun c b y => h c b y poles⟩
#print axioms entry75JinMaskedAll
end Q484.HeightGrid


namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
open Q484.Curve Q484.Main
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : Bool → K)
variable [((markedShort (g₂ true) (g₃ true))).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable [Algebra K ℂ] [(((markedShort (g₂ true) (g₃ true)).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort (g₂ true) (g₃ true)).a₄ (markedShort (g₂ true) (g₃ true)).a₆)

set_option maxHeartbeats 4200000
open Filter Q484.Scales Q484.Smooth
theorem entry75JinMaskedBase (S : Entry75JinSelection (g₂ true) (g₃ true) D jin)
    (M : Bool → WeierstrassCurve K)
    (eq₂ : ∀ b, g₂ b = (M b).c₄/12) (eq₃ : ∀ b, g₃ b = (M b).c₆/216)
    {L : Type} [NormedField L] [Algebra K L]
    (integral : ∀ b, ‖algebraMap K L (M b).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M b).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₆‖ ≤ 1) :
    ∀ {I : Type} [LinearOrder I] [Fintype I] {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)),
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    ∀ {F : Type} [NormedField F] [CharZero F] [DecidableEq F] [Countable F]
    [Algebra K F] (e : F →ₐ[K] D),
    let Ds := fun b => (markedShort (g₂ b) (g₃ b)).baseChange F
    let Ms := fun b => (M b).map (algebraMap K F)
    let h := entry75JinShiftedModels M g₂ g₃ eq₂ eq₃ e
    let h₁ := h.1
    let h₂ := h.2.1
    let h₃ := h.2.2.1
    let h₄ := h.2.2.2.1
    let h₆ := h.2.2.2.2.1
    ∀ [∀ b, (Ms b).IsElliptic] [∀ b, (Ds b).IsElliptic]
    (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N) (φs : ∀ b, Bs b ≃+ (Ds b).Point),
    ∃ β : (Ds true).Point → F, JetModelSlopeLaw (Ds true) (Ms true) (centerRestrict N
      (gridModelEquiv (Ms true).toAffine (Ds true) (h₁ true) (h₂ true) (h₃ true) (h₄ true) (h₆ true))) β ∧
    ∀ {U V G A : Type} [AddCommGroup G] (π : I → G →+ Bs true) (R Q : G) (_ : N • Q = R)
      (p : ℕ) [Fact p.Prime] (_ : ¬ p ∣ N) {L' : A → Type} [∀ v, NontriviallyNormedField (L' v)]
      [∀ v, CharZero (L' v)] [∀ v, CompleteSpace (L' v)] [∀ v, IsUltrametricDist (L' v)]
      [∀ v, NormedAlgebra ℚ_[p] (L' v)]
      (g : ∀ v, F →+* L' v) [∀ v, ((Ms true).map (g v)).IsElliptic]
      (W T : ∀ v, PowerSeries (L' v)) (ix : I → V) (pt : ∀ v, V → L' v) (cut : ℕ)
      (H : ∀ v, AddSubgroup ((Ms true).map (g v)).toAffine.Point)
      (param : ∀ v, parameterDisk p (L' v) ≃+ H v)
      (poles : I → Bs true),
    let inc := fun v => (rankArchDiskLong (Ds true) (g v) ((Ms true).map (g v)) (h₁ true) (h₂ true) (h₃ true)
      (by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄ (Ms true)])
      (by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆ (Ms true)])).comp (φs true).toAddMonoidHom
    (∀ v z, ‖g v (algebraMap K F z)‖ = ‖algebraMap K L z‖) →
    (∀ v, LongWEquation ((Ms true).map (g v)) (W v)) →
    (∀ v, PowerSeries.derivative ((PowerSeries.X : PowerSeries (L' v))*T v) = PowerSeries.subst ((PowerSeries.X : PowerSeries (L' v))*T v)
      (longField ((Ms true).map (g v)) (W v))) →
    (∀ v j, ‖pt v (ix j)‖ ≤ ((p:ℝ)^6)⁻¹) →
    (∀ v (q : parameterDisk p (L' v)), (param v q).val = longGroupPoint ((Ms true).map (g v)) (W v) (T v) q.val) →
    (∀ v j, inc v (π j R) = longGroupPoint ((Ms true).map (g v)) (W v) (T v) (pt v (ix j))) →
    let compatible := fun v (r : I → ZMod N × ZMod N) => ∀ j,
      rankArchTorusRow (π j) ((H v).comap (inc v)) Q = QuotientAddGroup.mk' ((H v).comap (inc v)) ((labs true).symm (r j)).val
    let G' := Multiplicative (Fin d → ZMod N)
    let pure := entry75JinMaskedPure Ds Bs labs φs idx p (fun j => π j Q) poles
    let approx := entry75JinAtomicApprox Ds Bs labs φs idx p β ((Ms true).c₄/12) ix cut
    let δ := (((p:ℝ)^2)⁻¹)^(cut+1)
    let R' := smoothR m
      ∃ r : A → I → ZMod N × ZMod N, (∀ v, compatible v (r v)) ∧
      ∀ (c : A → PairIndex I → ZMod N)
        (b : A → (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      let shift := fun v => rankArchShift idx (r v) (c v) (fun _ a _ => b v a)
      ∃ except : A → U → Finset G',
        (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (g v (pure y w))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G' / ⌊R'⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R'^31 ≤ Fintype.card (JetIndex d J × G') := by
  intro I _ _ d idx
  filter_upwards [entry75JinMaskedAll (g₂ true) (g₃ true) D jin S idx] with m rows
  intro k hk N F _ _ _ _ _ e Ds Ms h h₁ h₂ h₃ h₄ h₆ _ _ Bs _ _ labs φs
  obtain ⟨β,law,run⟩ := rows k hk Ds Ms Bs h₁ h₂ h₃ h₄ h₆ e.toRingHom (h.2.2.2.2.2 true) labs φs
  refine ⟨β,law,?_⟩
  intro U V G A _ π R Q hQ p _ cop L' _ _ _ _ _ g _ W T ix pt cut H param poles inc hn
  exact run (U:=U) π R Q hQ p cop g W T ix pt cut H param poles
    (entry75JinShiftedIntegral M integral g hn)
#print axioms entry75JinMaskedBase
end Q484.HeightGrid


namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
open Q484.Curve Q484.Main
variable {K : Type} [Field K] [NumberField K] (M : Bool → WeierstrassCurve K) [∀ b, (M b).IsElliptic]
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
variable [((markedShort ((M true).c₄/12) ((M true).c₆/216))).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable [Algebra K ℂ] [(((markedShort ((M true).c₄/12) ((M true).c₆/216)).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort ((M true).c₄/12) ((M true).c₆/216)).a₄ (markedShort ((M true).c₄/12) ((M true).c₆/216)).a₆)

set_option maxHeartbeats 4200000
open Filter Q484.Scales Q484.Smooth
include M in
theorem entry75JinMaskedFrame (S : Entry75JinSelection ((M true).c₄/12) ((M true).c₆/216) D jin)
    {L : Type} [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [IsUltrametricDist L] [CompleteSpace L]
    (integral : ∀ b, ‖algebraMap K L (M b).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M b).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₆‖ ≤ 1) :
    ∀ {I : Type} [LinearOrder I] [Fintype I] {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)),
    ∀ {V : Type} (ix : I → V) (_ : Function.Injective ix) (p : ℕ) [Fact p.Prime]
      [NormedAlgebra ℚ_[p] L]
      (P : I → (markedShort ((M true).c₄/12) ((M true).c₆/216)).Point) (n : ℕ)
      (_ : chosenJinFixedFrame L (M true) p P n),
    ∃ pt : V → L, (∀ i, ‖pt (ix i)‖ ≤ ((p:ℝ)^6)⁻¹) ∧
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    ∀ {F : Type} [NormedField F] [CharZero F] [DecidableEq F] [Countable F]
    [Algebra K F] (e : F →ₐ[K] D),
    let Ds := fun b => (markedShort ((M b).c₄/12) ((M b).c₆/216)).baseChange F
    let Ms := fun b => (M b).map (algebraMap K F)
    let h := entry75JinShiftedModels M (fun b => (M b).c₄/12) (fun b => (M b).c₆/216) (fun _ => rfl) (fun _ => rfl) e
    let h₁ := h.1
    let h₂ := h.2.1
    let h₃ := h.2.2.1
    let h₄ := h.2.2.2.1
    let h₆ := h.2.2.2.2.1
    ∀ [∀ b, (Ms b).IsElliptic] [∀ b, (Ds b).IsElliptic]
    (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N) (φs : ∀ b, Bs b ≃+ (Ds b).Point),
    ∃ β : (Ds true).Point → F, JetModelSlopeLaw (Ds true) (Ms true) (centerRestrict N
      (gridModelEquiv (Ms true).toAffine (Ds true) (h₁ true) (h₂ true) (h₃ true) (h₄ true) (h₆ true))) β ∧
    ∀ {U G A : Type} [AddCommGroup G] (π : I → G →+ Bs true) (R Q : G) (_ : N • Q = R)
      (_ : ¬ p ∣ N) (τ : A → F →ₐ[K] L)
      [∀ v, ((Ms true).map (τ v).toRingHom).IsElliptic]
      (cut : ℕ) (poles : I → Bs true)
      (_ : ∀ i, φs true (π i R) = weierstrassBasePoint (markedShort ((M true).c₄/12) ((M true).c₆/216)) F ((n:ℤ) • P i)),
    let g := fun v => (τ v).toRingHom
    let inc := fun v => (rankArchDiskLong (Ds true) (g v) ((Ms true).map (g v)) (h₁ true) (h₂ true) (h₃ true)
      (by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄ (Ms true)])
      (by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆ (Ms true)])).comp (φs true).toAddMonoidHom
    ∃ H : ∀ v, AddSubgroup ((Ms true).map (g v)).toAffine.Point,
    let compatible := fun v (r : I → ZMod N × ZMod N) => ∀ j,
      rankArchTorusRow (π j) ((H v).comap (inc v)) Q = QuotientAddGroup.mk' ((H v).comap (inc v)) ((labs true).symm (r j)).val
    let G' := Multiplicative (Fin d → ZMod N)
    let pure := entry75JinMaskedPure Ds Bs labs φs idx p (fun j => π j Q) poles
    let approx := entry75JinAtomicApprox Ds Bs labs φs idx p β ((Ms true).c₄/12) ix cut
    let δ := (((p:ℝ)^2)⁻¹)^(cut+1)
    let R' := smoothR m
      ∃ r : A → I → ZMod N × ZMod N, (∀ v, compatible v (r v)) ∧
      ∀ (c : A → PairIndex I → ZMod N)
        (b : A → (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      let shift := fun v => rankArchShift idx (r v) (c v) (fun _ a _ => b v a)
      ∃ except : A → U → Finset G',
        (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (g v (pure y w))
          (MvPolynomial.eval pt (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G' / ⌊R'⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R'^31 ≤ Fintype.card (JetIndex d J × G') := by
  intro I _ _ d idx V ix inj p _ _ P n frame
  obtain ⟨pt,hz,disks⟩ := entry75JinUniformDisk (M true) p P n frame
  have eq : ∀ i, Function.extend ix pt (fun _ => 0) (ix i) = pt i := fun i => inj.extend_apply _ _ i
  refine ⟨Function.extend ix pt (fun _ => 0),fun i => by rw [eq]; exact hz i,?_⟩
  filter_upwards [entry75JinMaskedBase (fun b => (M b).c₄/12) (fun b => (M b).c₆/216) D jin S M (fun _ => rfl) (fun _ => rfl) integral idx] with m rows
  intro k hk N F _ _ _ _ _ e Ds Ms h h₁ h₂ h₃ h₄ h₆ _ _ Bs _ _ labs φs
  obtain ⟨β,law,run⟩ := rows k hk e Bs labs φs
  refine ⟨β,law,?_⟩
  intro U G A _ π R Q hQ cop τ _ cut poles base g inc
  obtain ⟨W,T,H,param,hw,flow,he,hR⟩ :=
    disks τ π R (φs true).toAddMonoidHom base
      (fun v => (Ms true).map (g v)) (fun _ => rfl)
      (fun v => by change g v (Ds true).a₄ = _; rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄ (Ms true)])
      (fun v => by change g v (Ds true).a₆ = _; rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆ (Ms true)])
  refine ⟨H,?_⟩
  exact run (U:=U) (L':=fun _ => L) π R Q hQ p cop g (fun _ => W) (fun _ => T) ix
    (fun _ => Function.extend ix pt (fun _ => 0)) cut H param poles
    (fun v z => congrArg norm ((τ v).commutes z)) hw flow (fun _ i => by rw [eq]; exact hz i) he
    (fun v i => by rw [eq]; exact hR v i)
#print axioms entry75JinMaskedFrame
end Q484.HeightGrid
