import ZilberPink.ZEGeometry
import ZilberPink.ZEAngle
import ZilberPink.YXSweep

/-!
# Two covering sections with a single transition label

Start both lifts at the same specified point over the
upper lobe. Uniqueness of lifts gives agreement there.
One deck label at any point of the lower lobe then
determines the transition throughout that lobe.
-/

namespace ZilberPink.Energy.Hermitian

open Set EndAngle

variable {F Ω : Type*} [TopologicalSpace Ω] {X : FlatCover F Ω}
    {p : ℂ} {U : Set ℂ}

theorem FlatCover.sheet_of_simplyConnected (ho : IsOpen U) (hc : IsSimplyConnected U)
    (hu : U ⊆ X.base) {q : Ω} (hq : X.z q ∈ U) :
    ∃ S : Sheet X, S.region = U ∧ S.lift (X.z q) = q := by
  haveI := hc.simplyConnectedSpace
  haveI := ho.locPathConnectedSpace
  let f : C(U,X.base) := ⟨fun x => ⟨x.val,hu x.property⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨L,⟨_,he⟩,_⟩ := X.cover.existsUnique_continuousMap_lifts f ⟨X.z q,hq⟩ q rfl
  exact X.sheet_of_section ho L.continuous (fun z => congrArg Subtype.val (congrFun he z)) hq

structure EndSheets.Standard (D : EndSheets X p U) : Prop where
  right : D.S.region = piece U p (sector 1)
  left : D.T.region = piece U p (sector (-1))
  angle : D.v = fun z => value (z-p)

theorem EndAngle.Geometry.exists_sheets_at (h : Geometry p U) (hu : U ⊆ X.base)
    {q : Ω} (hq : X.z q ∈ piece U p (lobe 1)) :
    ∃ D : EndSheets X p U, D.Standard ∧ D.S.lift (X.z q) = q := by
  have h₁ := radial_sector (s := 1) (.inl rfl)
  have h₂ := radial_sector (s := -1) (.inr rfl)
  have hn := h.simple (radial_lobe (s := 1) (.inl rfl))
  have hs := h.simple (radial_lobe (s := -1) (.inr rfl))
  have hN := lobe_subset (U := U) (p := p) (s := 1) (.inl rfl)
  have hS := lobe_subset (U := U) (p := p) (s := -1) (.inr rfl)
  obtain ⟨S,he,hs'⟩ := FlatCover.sheet_of_simplyConnected (isOpen_piece h.isOpen h₁.isOpen)
    (h.simple h₁) (fun _ hz => hu hz.1) (hN hq).1
  obtain ⟨T,hf,ht'⟩ := FlatCover.sheet_of_simplyConnected (isOpen_piece h.isOpen h₂.isOpen)
    (h.simple h₂) (fun _ hz => hu hz.1) (hN hq).2
  rw [← he,← hf] at hN hS
  have en := T.agree S hn.isPathConnected.isConnected.isPreconnected
    (hN.trans inter_subset_right) (hN.trans inter_subset_left) hq (ht'.trans hs'.symm)
  obtain ⟨u,hu'⟩ := hs.nonempty
  obtain ⟨a,ha⟩ := X.transitive (S.lift u) (T.lift u)
    (Subtype.ext ((S.proj _ (hS hu').1).trans (T.proj _ (hS hu').2).symm))
  have es := T.agree (S.shift a) hs.isPathConnected.isConnected.isPreconnected
    (hS.trans inter_subset_right) (hS.trans inter_subset_left) hu' ha.symm
  obtain ⟨B,hb,hb'⟩ := exists_bound
  have hz (z : ℂ) (hm : z ∈ T.region) : z-p ≠ 0 := h₂.ne (hf ▸ hm).2
  let D : EndSheets X p U := {
    S := S, T := T, a := a
    cover := by rw [he,hf,h.cover]
    simpleS := he.symm ▸ h.simple h₁
    simpleT := hf.symm ▸ h.simple h₂
    v := fun z => value (z - p)
    B := B, pos := hb
    smooth := by
      intro z hm
      have hg : ContDiffAt ℝ 1 (fun x : ℂ => x - p) z := contDiffAt_id.sub contDiffAt_const
      have ht := (EndAngle.smooth (hz z hm)).comp z hg
      exact ht
    bounds := fun z hm => ⟨bounds _,by rw [fderiv_comp_sub]; exact hb' _ (hz z hm)⟩
    overlap := by
      intro z hm
      rw [he,hf,piece_overlap] at hm
      rcases hm with hn' | hs''
      · exact .inl ⟨upper (by simpa [lobe] using hn'.2),en hn'⟩
      exact .inr ⟨lower (by simpa [lobe] using hs''.2),es hs''⟩ }
  exact ⟨D,⟨he,hf,rfl⟩,hs'⟩

theorem EndAngle.Geometry.exists_sheets (h : Geometry p U) (hu : U ⊆ X.base) :
    ∃ D : EndSheets X p U, D.Standard := by
  obtain ⟨z,hz⟩ := (h.simple (radial_lobe (s := 1) (.inl rfl))).nonempty
  obtain ⟨q,hq⟩ := X.onto ⟨z,hu hz.1⟩
  have he : X.z q = z := congrArg Subtype.val hq
  obtain ⟨D,hd,_⟩ := h.exists_sheets_at hu (q := q) (by rwa [he])
  exact ⟨D,hd⟩

end ZilberPink.Energy.Hermitian
