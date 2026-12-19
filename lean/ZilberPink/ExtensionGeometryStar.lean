import ZilberPink.AABDense

/-!
# Contracting loops around thin sets

A point sees a star-shaped part of an open set by straight
segments. If the radial cone of the missing points is thin,
this part carries every loop class and is contractible.
-/

namespace ZilberPink.PathCover

open Set Filter Coordinates Metric Topology

variable {d : ℕ} {D B S T : Set (Vec d)} {x : Vec d}

private def visible (x : Vec d) (D : Set (Vec d)) := {y | segment ℝ x y ⊆ D}

private theorem open_visible (ho : IsOpen D) : IsOpen (visible x D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have h : ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (z - x) ∈ D := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun u : Vec d × ℝ => x + u.2 • (u.1 - x)) :=
      continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
    apply hc.continuousAt.eventually
    apply ho.mem_nhds
    apply hy
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  filter_upwards [h] with z hz
  change segment ℝ x z ⊆ D
  rw [segment_eq_image']
  rintro _ ⟨t,ht,rfl⟩
  exact hz t ht

private theorem star_visible : StarConvex ℝ x (visible x D) := by
  apply starConvex_iff_segment_subset.mpr
  intro y hy z hz
  exact ((convex_segment x y).segment_subset (left_mem_segment _ _ _) hz).trans hy

private theorem thin_path_ball (hD : IsOpen D) (ho : IsOpen S) (ht : ThinImage T) (hs : D \ S ⊆ T)
    (hx : x ∈ D) {W : Set (Vec d)} (hw : W ∈ 𝓝 x) :
    ∃ O ∈ 𝓝 x, O ⊆ W ∧ IsPathConnected (O ∩ S) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hx) hw)
  let O := ball x r
  have ho' : IsOpen O := isOpen_ball
  have hsub : O \ S ⊆ T := fun y hy => hs ⟨(hb hy.1).1,hy.2⟩
  have hn : ¬ O ⊆ T := fun h => not_isMeagre_of_isOpen ho' ⟨x,mem_ball_self hr⟩ (ht.meagre.mono h)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  have hyS : y ∈ S := by_contra fun he => hy' (hsub ⟨hy,he⟩)
  have he : O \ (O \ S) = O ∩ S := by ext; simp
  refine ⟨O,ball_mem_nhds _ hr,fun _ hz => (hb hz).2,(ho'.inter ho).isConnected_iff_isPathConnected.mp ?_⟩
  exact ⟨⟨y,hy,hyS⟩,he ▸ ht.isPreconnected_diff hsub (he.symm ▸ ho'.inter ho) (convex_ball _ _)⟩

private theorem thin_surjective (hD : IsOpen D) (ho : IsOpen S) (ht : ThinImage T) (hs : D \ S ⊆ T)
    (z : {u : D // u.val ∈ S}) :
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C({u : D // u.val ∈ S},D)) z) := by
  have hd : Dense ((Subtype.val : D → Vec d) ⁻¹' S) := by
    intro x
    refine mem_closure_iff_nhds.mpr fun W hW => ?_
    obtain ⟨O,_,hO,hp⟩ := thin_path_ball hD ho ht hs x.property (hD.isOpenMap_subtype_val.image_mem_nhds hW)
    obtain ⟨u,hu,hu'⟩ := hp.nonempty
    obtain ⟨v,hv,rfl⟩ := hO hu
    exact ⟨v,hv,hu'⟩
  have hp : LocalPaths ((Subtype.val : D → Vec d) ⁻¹' S) := by
    intro x W hW
    obtain ⟨O,hO,hh,hp⟩ := thin_path_ball hD ho ht hs x.property (hD.isOpenMap_subtype_val.image_mem_nhds hW)
    refine ⟨Subtype.val ⁻¹' O,continuous_subtype_val.continuousAt hO,fun y hy z hz => ?_⟩
    obtain ⟨γ,hγ⟩ := hp.joinedIn y.val hy z.val hz
    have hw (t) : γ t ∈ Subtype.val '' W := hh (hγ t).1
    have hd (t) : γ t ∈ D := by obtain ⟨a,_,ha⟩ := hw t; exact ha ▸ a.property
    let δ : Path y z :=
      { toFun := fun t => ⟨γ t,hd t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    refine ⟨δ,fun t => ⟨?_,(hγ t).2⟩⟩
    obtain ⟨a,ha,he⟩ := hw t
    exact (show a = δ t from Subtype.ext he) ▸ ha
  exact dense_surjective (hasBasis_of_isOpen hD) hd hp z

theorem subsingleton_of_thin_radial (hb : Convex ℝ B) (hD : IsOpen D) (hs : D ⊆ B) (u : D)
    (ht : ThinImage T) (he : ∀ y ∈ B \ D, ∀ c : ℂ, u.val + c • (y - u.val) ∈ T) :
    Subsingleton (FundamentalGroup D u) := by
  let x := u.val
  let S := visible x D
  have hx : x ∈ S := by simp [S,visible,x]
  have hS : S ⊆ D := fun y hy => hy (right_mem_segment _ _ _)
  have hthin : D \ S ⊆ T := by
    rintro y ⟨hy,hn⟩
    obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
    have hzB := hb.segment_subset (hs u.property) (hs hy) hz
    rw [segment_eq_image'] at hz
    obtain ⟨t,_,rfl⟩ := hz
    have hn' : t ≠ 0 := by rintro rfl; exact hz' (by simp [x])
    have h := he _ ⟨hzB,hz'⟩ (↑t⁻¹ : ℂ)
    change x + (↑t⁻¹ : ℂ) • (x + t • (y - x) - x) ∈ T at h
    rw [add_sub_cancel_left,show (↑t⁻¹ : ℂ) • (t • (y - x)) = t⁻¹ • (t • (y - x))
      from IsScalarTower.algebraMap_smul ℂ t⁻¹ _,inv_smul_smul₀ hn',add_sub_cancel] at h
    exact h
  let V : Set D := Subtype.val ⁻¹' S
  have hV : IsSimplyConnected V := by
    apply IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    have eq : Subtype.val '' V = S :=
      Subset.antisymm (image_preimage_subset ..) (fun y hy => ⟨⟨y,hS hy⟩,hy,rfl⟩)
    rw [eq]
    haveI : ContractibleSpace S := star_visible.contractibleSpace ⟨x,hx⟩
    exact inferInstanceAs (SimplyConnectedSpace S)
  haveI : SimplyConnectedSpace V := hV
  let z : V := ⟨u,hx⟩
  have hf := thin_surjective hD (open_visible hD) ht hthin z
  have hsub : Subsingleton (FundamentalGroup V z) := inferInstanceAs (Subsingleton (Path.Homotopic.Quotient z z))
  exact ⟨fun a b => by
    obtain ⟨c,rfl⟩ := hf a
    obtain ⟨e,rfl⟩ := hf b
    rw [hsub.elim c e]⟩

end ZilberPink.PathCover
