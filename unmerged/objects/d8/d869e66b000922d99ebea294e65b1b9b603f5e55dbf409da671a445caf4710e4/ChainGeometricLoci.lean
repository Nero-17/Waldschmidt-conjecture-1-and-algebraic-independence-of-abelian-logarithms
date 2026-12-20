import Q484.SingleCrystal.ChainPoleSelection

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Local Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {I : Type} [Fintype I] [LinearOrder I] {N d : ℕ} [NeZero N]
    {A D : Type} [AddCommGroup A] [AddCommGroup D]
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
    (β : killedBy N A ≃+ ZMod N × ZMod N) (Q P : I → A)

def curveTorsionHom : (Fin 2 → ZMod N) →+ A where
  toFun := curveBoxTorsion β
  map_zero' := by
    change (β.symm 0).val = 0
    rw [map_zero]; rfl
  map_add' v w := by
    change (β.symm ((v 0,v 1) + (w 0,w 1))).val = _
    rw [map_add]; rfl

def curvePoleHom (b : CurveBoxBlock I) : (Fin 2 → ZMod N) →+ A × D :=
  match b with
  | .inl _ => (-curveTorsionHom β).prod 0
  | .inr (.inl _) => (curveTorsionHom β).prod 0
  | .inr (.inr _) => (0 : (Fin 2 → ZMod N) →+ A).prod (curveTorsionHom β₀)

theorem curvePoleHom_inj (b : CurveBoxBlock I) : Function.Injective (curvePoleHom β₀ β b) := by
  intro v w h
  rcases b with i | (j|j)
  · exact curveBoxTorsion_injective β (neg_injective (congrArg Prod.fst h))
  · exact curveBoxTorsion_injective β (congrArg Prod.fst h)
  · exact curveBoxTorsion_injective β₀ (congrArg Prod.snd h)

def curvePoleSet (b : CurveBoxBlock I) : Finset (A × D) :=
  match b with
  | .inl i => (curveBoxPoles P i).image (fun x => (x,0))
  | .inr _ => {0}

theorem curvePoleSet_size (b : CurveBoxBlock I) :
    (curvePoleSet (D := D) P b).card ≤ 2 * Fintype.card I + 1 := by
  cases b with
  | inl i => exact card_image_le.trans (curveBoxPoles_card P i)
  | inr j => simp [curvePoleSet]

variable {T : Type} [Fintype T] [DecidableEq T]

def curveGeometricLoci (K : Finset T) (b : CurveBoxBlock I) :=
  curvePoleLocus (curvePoleHom β₀ β b) (curvePoleSet P b) K

theorem curveGeometricLoci_size (K : Finset T) (hK : K.card = 1+1) (b : CurveBoxBlock I) :
    (curveGeometricLoci β₀ β P K b).card ≤
      (2*Fintype.card I+1)^2 * N^(2*(1+(1+1)*(1-1))) :=
  curvePoleLocus_card _ _ K hK (curvePoleSet_size P b)

theorem curveGeometricSelection (e : Fin d ≃ Col I (PairIndex I))
    (f : T → CurveBoxBlock I → Fin 2 → ZMod N)
    (hf : f ∉ (powersetCard 2 (univ : Finset T)).biUnion
      (fun K => incidenceSamples K (productLoci (curveGeometricLoci β₀ β P K))))
    (x : Fin d → ZMod N) :
    (univ.filter fun i => ¬curveBoxPointKeep e β₀ β Q P (x + curveSampleEmbed e (f i))).card ≤
      Fintype.card (CurveBoxBlock I) := by
  let base : CurveBoxBlock I → A × D := fun b =>
    match b with
    | .inl i => (curveBoxMarkedPoint β Q i (x (e.symm .scalar)) (curveBoxPair e b x),0)
    | .inr (.inl _) => (curveBoxTorsion β (curveBoxPair e b x),0)
    | .inr (.inr _) => (0,curveBoxTorsion β₀ (curveBoxPair e b x))
  refine le_trans (card_le_card ?_) (curvePoleSelection (curvePoleHom β₀ β)
    (curvePoleHom_inj β₀ β) (curvePoleSet P) f hf base)
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra h
  apply (mem_filter.mp hi).2
  have add {B : Type} [AddCommGroup B] (b : killedBy N B ≃+ ZMod N × ZMod N)
      (v w : Fin 2 → ZMod N) :
      curveBoxTorsion b (v+w) = curveBoxTorsion b v + curveBoxTorsion b w :=
    map_add (curveTorsionHom b) v w
  refine ⟨?_,?_,?_⟩
  · intro j hj
    apply h
    refine ⟨.inl j,mem_image.mpr ⟨_,hj,?_⟩⟩
    have hsc : (x + curveSampleEmbed e (f i)) (e.symm .scalar) = x (e.symm .scalar) := by
      change x _ + curveSimultaneous e (f i) _ = _
      rw [curveSimultaneous_scalar,add_zero]
    change (_, (0:D)) = (_, (0:D)) + (-curveBoxTorsion β (f i (.inl j)),0)
    rw [hsc,curveSamplePair,curveBoxMarkedPoint,neg_add,add,← add_assoc,
      show curveBoxTorsion β (-(f i (.inl j))) = -curveBoxTorsion β (f i (.inl j)) from
        map_neg (curveTorsionHom β) _]
    simp [base,curveBoxMarkedPoint]
  · intro j hj
    apply h
    refine ⟨.inr (.inl j),mem_singleton.mpr ?_⟩
    rw [curveSamplePair,add] at hj
    exact Prod.ext hj (zero_add _)
  · intro j hj
    apply h
    refine ⟨.inr (.inr j),mem_singleton.mpr ?_⟩
    rw [curveSamplePair,add] at hj
    exact Prod.ext (zero_add _) hj

end
end Q484.JointCrystal

