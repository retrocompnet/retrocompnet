From RCN Require Import Types KeyTable AllocationTTL DistributedNetwork Proofs CRDT MerkleGossip RaftCoord CoordFailure EndpointFailure ABUpdateCrashSafety.

(** * Axiom & Assumption Verification Audit for All Main RCN Theorems *)

(** ** Types.v *)
Print Assumptions service_mgmt_disjoint.
Print Assumptions service_client_disjoint.
Print Assumptions mgmt_client_disjoint.
Print Assumptions rpc_is_service.
Print Assumptions dns_is_service.
Print Assumptions design_pdf_cidr_misaligned.
Print Assumptions design_pdf_upper_slash9_overlaps_service.

(** ** KeyTable.v *)
Print Assumptions LEASE_TTL_pos.
Print Assumptions peer_owns_ipb_iff.
Print Assumptions lookup_by_node_complete.
Print Assumptions lookup_by_key_complete.
Print Assumptions lookup_by_ip_complete.
Print Assumptions cryptokey_routing_unique_owner.
Print Assumptions mgmt_ip_authenticates_node.
Print Assumptions apply_delta_preserves_wf.
Print Assumptions apply_delta_single_enroll_sound.

(** ** AllocationTTL.v *)
Print Assumptions bucket_days_bounds.
Print Assumptions bucket_days_strictly_increasing.
Print Assumptions ttl_step_preserves_bounds.
Print Assumptions ttl_healthy_monotone.
Print Assumptions ttl_healthy_saturates_at_365.
Print Assumptions ttl_unhealthy_dealloc_bound.
Print Assumptions ttl_max_reclamation_days.

(** ** Proofs.v *)
Print Assumptions SysInv_reachable.
Print Assumptions reachable_server_wf.
Print Assumptions reachable_nodes_authentic_and_wf.
Print Assumptions node_epoch_monotone_step.
Print Assumptions node_epoch_monotone.
Print Assumptions node_rev_set_monotone_step.
Print Assumptions node_rev_set_monotone.
Print Assumptions clock_monotone_step.
Print Assumptions clock_monotone.
Print Assumptions no_central_data_transit.
Print Assumptions no_central_data_termination.
Print Assumptions delivered_packet_source_authenticated.
Print Assumptions outsider_cannot_deliver.
Print Assumptions revocation_enforced_after_sync.
Print Assumptions bounded_revocation_under_partition.
Print Assumptions direct_p2p_connectivity.
Print Assumptions relayed_p2p_connectivity.
Print Assumptions key_table_convergence_step.
Print Assumptions lease_refresh_restores_sync.
Print Assumptions mlkem_registration_preserves_commitment.
Print Assumptions mlkem_keys_globally_unique.
Print Assumptions delta_sync_preserves_authenticity_and_wf.
Print Assumptions delta_sync_enforces_revocation.

(** ** CRDT.v *)
Print Assumptions gset_merge_comm.
Print Assumptions gset_merge_assoc.
Print Assumptions gset_merge_idem.
Print Assumptions gset_revocation_monotone.
Print Assumptions gset_immediate_cutoff_despite_stale_epoch.
Print Assumptions lww_merge_comm.
Print Assumptions lww_merge_assoc.
Print Assumptions lww_merge_idem.
Print Assumptions lww_orthogonal_to_keytable.
Print Assumptions maxreg_merge_comm.
Print Assumptions maxreg_merge_assoc.
Print Assumptions maxreg_merge_idem.
Print Assumptions maxreg_no_false_neglect.

(** ** MerkleGossip.v *)
Print Assumptions merkle_root_determines_tree.
Print Assumptions merkle_stale_root_rejected.
Print Assumptions merkle_anti_entropy_soundness.
Print Assumptions merkle_inclusion_proof_sound.
Print Assumptions merkle_subtree_reconcile_sound.

(** ** RaftCoord.v *)
Print Assumptions quorum_intersection.
Print Assumptions raft_election_safety.
Print Assumptions raft_log_matching_prefix.
Print Assumptions raft_leader_completeness.
Print Assumptions raft_committed_entry_unique.
Print Assumptions raft_state_machine_safety.

(** ** CoordFailure.v *)
Print Assumptions coord_down_steps_preserve_server.
Print Assumptions coord_down_steps_are_steps.
Print Assumptions coord_outage_p2p_survives_within_lease.
Print Assumptions coord_outage_fail_closed_after_lease_expiry.
Print Assumptions coord_recovery_restores_p2p_connectivity.
Print Assumptions stale_backup_blocks_sync.
Print Assumptions epoch_bump_unblocks_sync.
Print Assumptions backup_restore_bump_revocation_safety.
Print Assumptions outage_crdt_revocation_still_enforced.

(** ** EndpointFailure.v *)
Print Assumptions node_offline_steps_preserve_node.
Print Assumptions node_offline_steps_are_steps.
Print Assumptions endpoint_crash_isolates_other_peers.
Print Assumptions endpoint_reboot_preserves_anti_rollback.
Print Assumptions pi_wall_clock_skew_bypass_diagnosis.
Print Assumptions monotonic_lease_defeats_rtc_skew.
Print Assumptions sd_loss_revoke_and_reenroll_isolates_old_key.
Print Assumptions adversary_action_is_step.
Print Assumptions compromised_endpoint_blast_radius_bounded.

(** ** ABUpdateCrashSafety.v *)
Print Assumptions ab_flash_preserves_active_slot.
Print Assumptions ab_confirm_boot_guard_sound.
Print Assumptions ab_at_least_one_good_slot_invariant.
Print Assumptions ab_bad_ota_rolls_back_in_two_boots.
Print Assumptions ab_bad_ota_rolls_back_from_a_to_b.
Print Assumptions ab_corrupt_uboot_dat_recovers_to_slot_a.
Print Assumptions ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots.
Print Assumptions power_pull_preserves_ro_rootfs.
Print Assumptions power_pull_preserves_committed_db_and_rolls_back_in_flight.
Print Assumptions committed_tx_durable_across_power_pull.
Print Assumptions overlay_upgrade_visible_when_unshadowed.
Print Assumptions overlay_persisted_data_survives_upgrade.
Print Assumptions overlay_shadow_and_whiteout_semantics.
