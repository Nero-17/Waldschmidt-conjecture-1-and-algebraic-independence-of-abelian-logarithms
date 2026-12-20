import Q484.SignedFull.DirectPsiOrbitRecvFamily
import Q484.HeightFull.OrbitBaseJet
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height
section
variable {I : Type} [LinearOrder I] {d N : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
theorem rankArchShiftAut (e : Fin d ≃ Col I (PairIndex I))
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
    (hf : ∀ a b, f (a+b) = f a + f b) :
    ∃ T : CoordinateAut (Col I (PairIndex I)) N,
      rankArchShift e r c (fun _ a _ => f a) = orbitGridPerm e T := by
  let D := MOneCoords I (ZMod N) × PureCopies (ZMod N)
  let u : D ≃+ D :=
    { toEquiv := rankArchShiftLabels r c (fun _ a _ => f a)
      map_add' := by
        rintro ⟨⟨s,a,b⟩,x⟩ ⟨⟨t,h,k⟩,y⟩
        refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
        · change a + h + (s+t) • r = a + s • r + (h + t • r)
          rw [add_smul]
          abel
        · change b + k + f (a+h) + (s+t) • c = b + f a + s • c + (k + f h + t • c)
          rw [hf,add_smul]
          abel }
  let v := LinearEquiv.ofBijective (u.toAddMonoidHom.toZModLinearMap N) u.bijective
  refine ⟨(columnSplit I N).trans (v.trans (columnSplit I N).symm), ?_⟩
  apply Equiv.ext
  intro y
  rfl
#print axioms rankArchShiftAut
end
end Q484.HeightGrid
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {I B F K G : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem rankArchTorusShiftAdd (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (χ : J → G →+ Additive Kˣ) (R Q : G) (hQ : N • Q = R)
    (hR : ∀ j, ((χ j R).toMul : K) = NormedSpace.exp ((n:K) * gamma j))
    (tors : (Row × Cent) →+ G) (kill : ∀ a, N • tors a = 0)
    (axis : ∀ b j, ((χ j (tors (0,b))).toMul : K) = σ ((root (b j)).val.toMul : F))
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent), (∀ a b, f (a+b) = f a + f b) ∧
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    ((χ j (t.1.val • Q + tors t.2)).toMul : K) =
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) := by
  choose c _ hc using fun j => rankArchTorusPowerRadius p N hpN n (gamma j) (hg j) (χ j) R Q hQ (hR j) σ root
  choose f hf using fun a j => rankArchTorusLabel σ root (χ j) (tors (a,0)) (kill _)
  refine ⟨c,f,?_,?_⟩
  · intro a b
    funext j
    change f (a+b) j = f a j + f b j
    apply root.injective
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    apply σ.injective
    rw [← hf, show tors (a+b,0) = tors (a,0) + tors (b,0) by rw [← map_add]; simp,
      map_add, map_add root]
    change ((χ j (tors (a,0))).toMul : K) * ((χ j (tors (b,0))).toMul : K) =
      σ (((root (f a j)).val.toMul : F) * ((root (f b j)).val.toMul : F))
    rw [map_mul,hf,hf]
  intro shift y j t x
  have hs := rankArchShift_split e r c (fun _ a _ => f a) y
  have hx : x (.inl ()) = (t.1.val:F)/N := by
    dsimp only [x,chosenGeneratorPoint,shift]
    rw [hs]
  have hy : x (.inr (.inr (j,true))) =
      ((root (t.2.2 j + f t.2.1 j + t.1*c j)).val.toMul : F) := by
    dsimp only [x,chosenGeneratorPoint,shift]
    rw [hs]
    rfl
  have split : tors t.2 = tors (t.2.1,0) + tors (0,t.2.2) := by
    rw [← map_add]
    simp
  have mul (a b : G) : ((χ j (a+b)).toMul : K) =
      ((χ j a).toMul : K) * ((χ j b).toMul : K) := by rw [map_add]; rfl
  have rm (a b : ZMod N) : ((root (a+b)).val.toMul : F) =
      ((root a).val.toMul : F) * ((root b).val.toMul : F) := by rw [map_add]; rfl
  rw [hx,hy,split,mul,mul,hc j,hf,axis,rm,rm]
  simp only [map_mul,map_div₀,map_natCast]
  ring

#print axioms rankArchTorusShiftAdd
end
end Q484.HeightGrid

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {I B F K G : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem rankArchTorusReceiveAdd (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = R)
    (tors : (Row × Cent) →+ G) (kill : ∀ a, N • tors a = 0)
    (good : J → G → Prop)
    (avoid : ∀ j (S : Finset G), S.card ≤ 4 → ∃ a, ∀ b ∈ S, good j (a+b))
    (ρ : J → G → F) (V : J → G → K)
    (nz : ∀ j a, good j a → σ (ρ j a) / V j a ≠ 0)
    (law : ∀ j a b, good j a → good j b → good j (a+b) →
      σ (ρ j (a+b)) / V j (a+b) = σ (ρ j a) / V j a * (σ (ρ j b) / V j b))
    (base : ∀ j, ∃ a, good j a ∧ good j (R+a) ∧
      σ (ρ j (R+a)) / V j (R+a) = NormedSpace.exp ((n:K)*gamma j) * (σ (ρ j a) / V j a))
    (axis : ∀ b j, ∃ a, good j a ∧ good j (tors (0,b)+a) ∧
      ρ j (tors (0,b)+a) = ((root (b j)).val.toMul : F) * ρ j a ∧
      V j (tors (0,b)+a) = V j a)
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent), (∀ a b, f (a+b) = f a + f b) ∧
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := t.1.val • Q + tors t.2
    good j g → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  obtain ⟨χ,hχ⟩ := MarkedUnit.rankArchTorusCharacterGood good avoid
    (fun j a => σ (ρ j a) / V j a) nz law
  have read (j : J) (u a : G) (w : K) (ha : good j a) (hu : good j (u+a))
      (hw : σ (ρ j (u+a)) / V j (u+a) = w * (σ (ρ j a) / V j a)) :
      ((χ j u).toMul : K) = w := by
    apply mul_right_cancel₀ (nz j a ha)
    rw [← hw, ← hχ j (u+a) hu, ← hχ j a ha, map_add]
    rfl
  have hR (j : J) : ((χ j R).toMul : K) = NormedSpace.exp ((n:K) * gamma j) := by
    obtain ⟨a,ha,hra,h⟩ := base j
    exact read j R a _ ha hra h
  have haxis (b : Cent) (j : J) : ((χ j (tors (0,b))).toMul : K) =
      σ ((root (b j)).val.toMul : F) := by
    obtain ⟨a,ha,hba,hρ,hV⟩ := axis b j
    apply read j _ a _ ha hba
    rw [hρ,hV,map_mul,mul_div_assoc]
  obtain ⟨c,f,hadd,hf⟩ := rankArchTorusShiftAdd e β coord σ root p hpN n gamma hg χ R Q hQ hR tors kill haxis r
  refine ⟨c,f,hadd,?_⟩
  intro shift y j t x g h
  have hV : V j g ≠ 0 := fun he => nz j g h (by rw [he,div_zero])
  exact (eq_div_iff hV).mp ((hf y j).symm.trans (hχ j g h))

#print axioms rankArchTorusReceiveAdd
end
end Q484.HeightGrid

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {I B F K G : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem rankArchTorusReceiveOrbitAdd (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (good : J → G → Prop)
    (avoid : ∀ j (S : Finset G), S.card ≤ 4 → ∃ a, ∀ b ∈ S, good j (a+b))
    (ρ : J → G → F) (V : J → G → K)
    (nz : ∀ j a, good j a → σ (ρ j a) / V j a ≠ 0)
    (law : ∀ j a b, good j a → good j b → good j (a+b) →
      σ (ρ j (a+b)) / V j (a+b) = σ (ρ j a) / V j a * (σ (ρ j b) / V j b))
    (base : ∀ j, ∃ a, good j a ∧ good j (R+a) ∧
      σ (ρ j (R+a)) / V j (R+a) = NormedSpace.exp ((n:K)*gamma j) * (σ (ρ j a) / V j a))
    (axis : ∀ b j, ∃ a, good j a ∧ good j ((basis.symm (0,b)).val+a) ∧
      ρ j ((basis.symm (0,b)).val+a) = ((root (b j)).val.toMul : F) * ρ j a ∧
      V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent), (∀ a b, f (a+b) = f a + f b) ∧
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    good j g → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  let tors : (Row × Cent) →+ G :=
    { toFun := fun a => (basis.symm a).val
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro a b; rw [map_add]; rfl }
  exact rankArchTorusReceiveAdd e β coord σ root p hpN n gamma hg R Q hQ tors
    (fun a => (basis.symm a).property) good avoid ρ V nz law base axis r

#print axioms rankArchTorusReceiveOrbitAdd
end
end Q484.HeightGrid

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
open Q484.HeightDisk Q484.Signed.Direct
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
variable {I F K G : Type} [LinearOrder I] {B : PsiAxis I → Type} [∀ i, AddCommGroup (B i)] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : ∀ i, killedBy N (B i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B i → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "OrbitY" => Multiplicative (Fin d → ZMod N)

theorem rankFamilyMarkedAdd (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (row : ∀ i, G →+ H i) (ι : ∀ i : I, B (.inl i) →+ H i)
    (ht : ∀ (a : Row × Cent) (i : I), row i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)
    (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B (.inl i)) => ι i z.val)) (hN : 4 < N * N)
    (hR : ∀ i, row i R = 0)
    (ρ : J → G → F) (V : J → G → K)
    (nz : ∀ j a, row j.val.1 a ≠ 0 → σ (ρ j a) / V j a ≠ 0)
    (law : ∀ j a b, row j.val.1 a ≠ 0 → row j.val.1 b ≠ 0 → row j.val.1 (a+b) ≠ 0 →
      σ (ρ j (a+b)) / V j (a+b) = σ (ρ j a) / V j a * (σ (ρ j b) / V j b))
    (base : ∀ j, ∃ a, row j.val.1 a ≠ 0 ∧ 
      σ (ρ j (R+a)) / V j (R+a) = NormedSpace.exp (gamma j) * (σ (ρ j a) / V j a))
    (axis : ∀ b j, ∃ a, row j.val.1 a ≠ 0 ∧ 
      ρ j ((basis.symm (0,b)).val+a) = ((root (b j)).val.toMul : F) * ρ j a ∧
      V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent), (∀ a b, f (a+b) = f a + f b) ∧
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : OrbitY) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenManyGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    row j.val.1 g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  let good (j : J) (g : G) := row j.val.1 g ≠ 0
  have avoid := rankFamilyRow_avoid β basis row ι ht hinj hN
  obtain ⟨χ,hχ⟩ := MarkedUnit.rankArchTorusCharacterGood good avoid
    (fun j a => σ (ρ j a) / V j a) nz law
  refine rankArchTorusReceiveOrbitAdd e (β (.inr (.inl 0))) (coord (.inr (.inl 0))) σ root p hpN n gamma hg (n • R) Q hQ basis good avoid ρ V nz law ?_ ?_ r
  · intro j
    obtain ⟨a,ha,he⟩ := base j
    have plus (u : G) (hu : good j u) : good j (R+u) := by
      change row j.val.1 (R+u) ≠ 0
      rw [map_add,hR,zero_add]
      exact hu
    have mul (u : G) : ((χ j (R+u)).toMul : K) = ((χ j R).toMul : K) * ((χ j u).toMul : K) := by
      rw [map_add]; rfl
    have val : ((χ j R).toMul : K) = NormedSpace.exp (gamma j) := by
      apply mul_right_cancel₀ (nz j a ha)
      rw [← he, ← hχ j (R+a) (plus a ha), ← hχ j a ha, mul]
    refine rankArchTorusBaseRadius p n (gamma j) (hg j) R a (good j) (fun u => σ (ρ j u) / V j u) ha ?_
    intro u hu
    refine ⟨plus u hu,?_⟩
    rw [← hχ j (R+u) (plus u hu), ← hχ j u hu, mul,val]
  · intro b j
    obtain ⟨a,ha,hρ,hV⟩ := axis b j
    refine ⟨a,ha,?_,hρ,hV⟩
    change row j.val.1 ((basis.symm (0,b)).val+a) ≠ 0
    rw [map_add,ht]
    simp only [Pi.zero_apply,map_zero,AddSubgroup.coe_zero,zero_add]; exact ha
theorem rankFamilyJointAdd (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (row : ∀ i, G →+ H i) (ι : ∀ i : I, B (.inl i) →+ H i)
    (ht : ∀ (a : Row × Cent) (i : I), row i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)
    (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B (.inl i)) => ι i z.val)) (hN : 4 < N * N)
    (hR : ∀ i, row i R = 0)
    (ρ : J → G → F) (V : J → G → K)
    (laws : ∀ j,
      (∀ u, row j.val.1 u ≠ 0 → σ (ρ j u) / V j u ≠ 0) ∧
      (∀ u t, row j.val.1 u ≠ 0 → row j.val.1 t ≠ 0 → row j.val.1 (u+t) ≠ 0 →
        σ (ρ j (u+t)) / V j (u+t) = σ (ρ j u) / V j u * (σ (ρ j t) / V j t)) ∧
      ∃ u, row j.val.1 u ≠ 0 ∧ σ (ρ j (R+u)) / V j (R+u) =
        NormedSpace.exp (gamma j) * (σ (ρ j u) / V j u))
    (axis : ∀ b j a, ρ j (a+(basis.symm (0,b)).val) = ρ j a * ((root (b j)).val.toMul : F))
    (invariant : ∀ b j a, row j.val.1 a ≠ 0 → V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) (hq : ∀ i, row i Q = ι i ((β (.inl i)).symm (r i)).val) :
    ∃ (c : Cent) (f : Row → Cent), (∀ a b, f (a+b) = f a + f b) ∧
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : OrbitY) (i : I), row i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) =
      ι i (chosenManyGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧
    ∀ (y : OrbitY) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenManyGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    row j.val.1 g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  have hm := rankFamilyMarkedAdd e β coord σ root p hpN n gamma hg R Q hQ basis row ι ht hinj
    hN hR ρ V (fun j => (laws j).1) (fun j => (laws j).2.1) (fun j => (laws j).2.2) (by
    intro b j
    obtain ⟨a,ha,_⟩ := (laws j).2.2
    exact ⟨a,ha,by rw [add_comm,axis,mul_comm],invariant b j a ha⟩) r
  obtain ⟨c,f,hadd,h⟩ := hm
  exact ⟨c,f,hadd,fun y i => rankFamilyRow_shift e β basis row ι ht Q r hq c f y i,h⟩
#print axioms rankFamilyJointAdd
end
end Q484.HeightGrid


