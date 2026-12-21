import ZilberPink.BKUCoupledRelation
import ZilberPink.AVEmbedding
import ZilberPink.TRGenericGroup

/-! Filtered comparison maps on the common quotient of two dominant systems. -/

namespace ZilberPink.Coordinates.CoupledLie

open Set Function Matrix
noncomputable section

variable {A B C : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    {f : C.X → A.X} {g : C.X → B.X}

def Comparison (u : A.X) (v : B.X) (L : Matrix (Fin s) (Fin r) ℂ) (R : Matrix (Fin r) (Fin s) ℂ)
    (x : A.X) (y : B.X) : Prop :=
  ∀ p : ℤ, L.mulVec '' step V.label (V.H u x) p ⊆ step W.label (W.H v y) p ∧
    R.mulVec '' step W.label (W.H v y) p ⊆ step V.label (V.H u x) p

private theorem torus_near (hw : V.weight = 0) (x : A.X) :
    A.M.Near x fun y => (V.H x y).det ≠ 0 ∧ ∀ z ≠ 0, torusOperator 0 V.label (V.H x y) z ∈ V.genericGroup x := by
  have h := (V.exists_genericGroup_near A.smooth (V.openPatch x x (V.covers x))).1
  unfold Variation.GroupGerm at h
  refine h.mono fun y hy => ?_
  obtain ⟨hi,hg⟩ := hy (mem_univ y)
  have hb := (V.polarized _ _ hi).basis
  refine ⟨hb,fun z hz => ?_⟩
  rw [←hw]
  exact hg (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hb hz))

theorem exists_comparison (hv : V.weight = 0) (hw : W.weight = 0)
    (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)
    (h₁ : DenseRange f) (h₂ : DenseRange g) (t : C.X) (K : Relations r s)
    (hl : ∀ x, ∃ y, (x,y) ∈ K) (hr : ∀ y, ∃ x, (x,y) ∈ K)
    (hK : ∀ (σ : ℂ ≃+* ℂ) x y, (x,y) ∈ K → (σ ∘ x,σ ∘ y) ∈ K)
    (hn : C.M.Near t fun u => ∀ z ≠ 0, ∀ x y, (x,y) ∈ K →
      ((torusOperator 0 V.label (V.H (f t) (f u)) z).mulVec x,
       (torusOperator 0 W.label (W.H (g t) (g u)) z).mulVec y) ∈ K) :
    ∃ (L : Matrix (Fin s) (Fin r) ℂ) (R : Matrix (Fin r) (Fin s) ℂ) (P : Complement (axis K)),
      L * R = P.val ∧ (∀ T ∈ W.genericGroup (g t), Commute P.val T) ∧
      C.M.Near t fun u => Comparison V W (f t) (g t) L R (f u) (g u) := by
  obtain ⟨S,hS⟩ := exists_complement V hv hf h₁ t (axis (flip K)) (by
    intro σ v h
    change (σ ∘ v,0) ∈ K
    simpa only [show σ ∘ (0 : Vec s) = 0 from funext fun _ => σ.map_zero] using hK σ v 0 h) (by
    refine hn.mono fun _ hu z hz v hv' => ?_
    change (_,0) ∈ K
    simpa only [mulVec_zero] using hu z hz v 0 hv')
  obtain ⟨P,hP⟩ := exists_complement W hw hg h₂ t (axis K) (by
    intro σ v h
    change (0,σ ∘ v) ∈ K
    simpa only [show σ ∘ (0 : Vec r) = 0 from funext fun _ => σ.map_zero] using hK σ 0 v h) (by
    refine hn.mono fun _ hu z hz v hv' => ?_
    change (0,_) ∈ K
    simpa only [mulVec_zero] using hu z hz 0 v hv')
  obtain ⟨L,hL⟩ := exists_map P hl
  obtain ⟨R,hR⟩ := exists_map S hr
  have ht := hf.preimage_near (y:=t) (torus_near V hv (f t))
  have hu := hg.preimage_near (y:=t) (torus_near W hw (g t))
  refine ⟨L,R,P,hL.comp hR hr,hP,((ht.and hu).and hn).mono ?_⟩
  rintro u ⟨⟨⟨hb,hb'⟩,⟨hc,hc'⟩⟩,ht'⟩ p
  have he : WeightZeroMap L V.label (V.H (f t) (f u)) W.label (W.H (g t) (g u)) :=
    fun z hz => hL.intertwines hl (hP _ (hc' z hz)) (ht' z hz)
  have he' : WeightZeroMap R W.label (W.H (g t) (g u)) V.label (V.H (f t) (f u)) :=
    fun z hz => hR.intertwines hr (hS _ (hb' z hz)) (fun a b h => ht' z hz b a h)
  exact ⟨(he.maps_step hb hc p).image_subset,(he'.maps_step hc hb p).image_subset⟩

end
end ZilberPink.Coordinates.CoupledLie
