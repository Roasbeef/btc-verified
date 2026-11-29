//go:build coreoracle

package main

/*
#include <bitcoinkernel.h>

// The caller supplies one funding output and one spending input. Keep all
// opaque handles and the prevout array on the C side of the cgo boundary.
static int verify_spend(const void *funding_bytes, size_t funding_len,
                        const void *spend_bytes, size_t spend_len,
                        btck_ScriptVerifyStatus *status) {
    btck_Transaction *funding = btck_transaction_create(funding_bytes, funding_len);
    btck_Transaction *spend = btck_transaction_create(spend_bytes, spend_len);
    btck_PrecomputedTransactionData *data = NULL;
    int result = -1;
    if (funding == NULL || spend == NULL ||
        btck_transaction_count_outputs(funding) != 1 ||
        btck_transaction_count_inputs(spend) != 1) {
        goto done;
    }
    const btck_TransactionOutput *prevouts[] = {btck_transaction_get_output_at(funding, 0)};
    data = btck_precomputed_transaction_data_create(spend, prevouts, 1);
    if (data == NULL) {
        goto done;
    }
    const btck_ScriptVerificationFlags flags =
        btck_ScriptVerificationFlags_P2SH | btck_ScriptVerificationFlags_DERSIG |
        btck_ScriptVerificationFlags_NULLDUMMY |
        btck_ScriptVerificationFlags_CHECKLOCKTIMEVERIFY |
        btck_ScriptVerificationFlags_CHECKSEQUENCEVERIFY |
        btck_ScriptVerificationFlags_WITNESS | btck_ScriptVerificationFlags_TAPROOT;
    result = btck_script_pubkey_verify(
        btck_transaction_output_get_script_pubkey(prevouts[0]),
        btck_transaction_output_get_amount(prevouts[0]), spend, data, 0, flags, status);
done:
    if (data != NULL) btck_precomputed_transaction_data_destroy(data);
    if (spend != NULL) btck_transaction_destroy(spend);
    if (funding != NULL) btck_transaction_destroy(funding);
    return result;
}
*/
import "C"

import (
	"fmt"
	"unsafe"
)

func verifyCore(funding, spend []byte) (bool, error) {
	var status C.btck_ScriptVerifyStatus
	result := C.verify_spend(
		unsafe.Pointer(&funding[0]), C.size_t(len(funding)),
		unsafe.Pointer(&spend[0]), C.size_t(len(spend)), &status,
	)
	if result < 0 {
		return false, fmt.Errorf("libbitcoinkernel could not initialize the transactions and prevout data")
	}
	if status != C.btck_ScriptVerifyStatus_OK {
		return false, fmt.Errorf("libbitcoinkernel returned API status %d", status)
	}
	return result == 1, nil
}
